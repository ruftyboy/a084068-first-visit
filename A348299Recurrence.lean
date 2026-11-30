import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The exact zero-position recurrence for OEIS A348299

The signed-walk endpoint lemmas below are adapted from npnelson's Apache-2.0
proof in Left to Solve PR 50211 (see the published proof for attribution).
The exact inverse-image calculation and the resulting ordered enumeration
address the separate recurrence conjecture in the OEIS entry.
-/

namespace A348299
noncomputable def alpha : ℝ := Real.sqrt 2 - 1
noncomputable def f (n : ℕ) := ⌊(n:ℝ)*alpha⌋₊
noncomputable def b (j : ℕ) := 2*j+f j

theorem alpha_bounds : 0 < alpha ∧ 2*alpha < 1 := by
  have s := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h := Real.sqrt_nonneg (2:ℝ)
  unfold alpha
  constructor <;> nlinarith

theorem f_zero : f 0 = 0 := by simp [f]

theorem f_step (n : ℕ) : f (n+1)=f n ∨ f (n+1)=f n+1 := by
  have ha := alpha_bounds
  have lo := Nat.floor_le (show 0 ≤ (n:ℝ)*alpha by exact mul_nonneg (by positivity) ha.1.le)
  have hi := Nat.lt_floor_add_one ((n:ℝ)*alpha)
  have lo' := Nat.floor_le (show 0 ≤ ((n+1:ℕ):ℝ)*alpha by exact mul_nonneg (by positivity) ha.1.le)
  have hi' := Nat.lt_floor_add_one (((n+1:ℕ):ℝ)*alpha)
  push_cast at lo' hi'
  have h₁ : (⌊(n:ℝ)*alpha⌋₊:ℝ) < ⌊((n:ℝ)+1)*alpha⌋₊ + 1 := by nlinarith
  have h₂ : (⌊((n:ℝ)+1)*alpha⌋₊:ℝ) < ⌊(n:ℝ)*alpha⌋₊ + 2 := by nlinarith
  unfold f
  norm_cast at h₁ h₂
  omega

theorem f_cut (n j : ℕ) (hj : 0<j) : f n < j ↔ n ≤ b j := by
  have ha := alpha_bounds.1
  have irr : Irrational alpha := by simpa [alpha] using irrational_sqrt_two.sub_natCast 1
  have ne : (n:ℝ)*alpha ≠ j := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using (Nat.cast_ne_zero.mpr hj.ne' : (j:ℝ) ≠ 0).symm
    · have h := irrational_natCast_mul_iff.mpr ⟨hn.ne', irr⟩
      simpa using h.ne_rat (j:ℚ)
  have inv : alpha * (2+alpha) = 1 := by
    unfold alpha
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hB : b j = ⌊(j:ℝ)*(2+alpha)⌋₊ := by
    rw [mul_add, mul_comm (j:ℝ) 2, add_comm, ← Nat.cast_ofNat (n:=2) (R:=ℝ), ← Nat.cast_mul,
      Nat.floor_add_natCast (by positivity : 0≤(j:ℝ)*alpha)]
    simp [b,f,add_comm]
  rw [hB, Nat.le_floor_iff (by positivity), f, Nat.floor_lt (by positivity)]
  calc
    (n:ℝ)*alpha < j ↔ (n:ℝ)*alpha ≤ j := ⟨le_of_lt,fun h => lt_of_le_of_ne h ne⟩
    _ ↔ (n:ℝ) ≤ j*(2+alpha) := by
      have eq : ((j:ℝ)*(2+alpha))*alpha=j := by linear_combination (j:ℝ)*inv
      constructor
      · intro hn
        exact (mul_le_mul_iff_left₀ ha).mp (show (n:ℝ)*alpha ≤ ((j:ℝ)*(2+alpha))*alpha by rwa [eq])
      · intro hn
        simpa only [eq] using mul_le_mul_of_nonneg_right hn ha.le
/-- The walk follows a line of slope `(-1)^j` throughout block `j`. -/
theorem block_linearity (f b : ℕ → ℕ) (P : ℕ → ℤ)
    (cut : ∀ n j, 0<j → (f n<j ↔ n≤b j))
    (recP : ∀ n, P (n+1)=P n+(-1)^(f (n+1))) (j n : ℕ)
    (hlo : b j ≤ n) (hhi : n ≤ b (j+1)) :
    P n = P (b j) + ((n-b j : ℕ) : ℤ)*(-1)^j := by
  have walk (t : ℕ) (ht : b j+t≤b (j+1)) :
      P (b j+t) = P (b j) + (t : ℤ)*(-1)^j := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hi := (cut (b j+(t+1)) (j+1) (by omega)).mpr ht
      have lo : j ≤ f (b j+(t+1)) := by
        by_contra! h
        have := (cut (b j+(t+1)) j (by omega)).mp h
        omega
      have label : f (b j+t+1) = j := by rw [Nat.add_assoc]; omega
      rw [show b j+(t+1) = b j+t+1 by omega, recP, label, ih (by omega)]
      push_cast
      ring
  simpa only [Nat.add_sub_of_le hlo] using walk (n-b j) (by omega)

/-- At a block endpoint the walk is a smaller copy of itself, plus 2 at odd endpoints. -/
theorem endpoint_all (f b : ℕ → ℕ) (P : ℕ → ℤ) (hf0 : f 0=0)
    (hb : ∀ j, b j=2*j+f j)
    (step : ∀ n, f (n+1)=f n ∨ f (n+1)=f n+1)
    (cut : ∀ n j, 0<j → (f n<j ↔ n≤b j))
    (recP : ∀ n, P (n+1)=P n+(-1)^(f (n+1))) (j : ℕ) :
    P (b j) = P (f j) + (1-(-1 : ℤ)^j) := by
  induction j with
  | zero => simp [hb,hf0]
  | succ j ih =>
    have useBlock := block_linearity f b P cut recP j (b (j+1))
    rcases step j with h | h
    · have len : b (j+1)=b j+2 := by rw [hb,hb,h]; omega
      have eq := useBlock (by omega) (le_refl _)
      rw [show b (j+1)-b j=2 by omega, ih] at eq
      rw [eq,h,pow_succ]
      push_cast
      ring
    · have len : b (j+1)=b j+3 := by rw [hb,hb,h]; omega
      have eq := useBlock (by omega) (le_refl _)
      rw [show b (j+1)-b j=3 by omega, ih] at eq
      have endp : b (f j+1)=j := by
        have hlow := (cut j (f j+1) (by omega)).mp (by omega)
        have hup : ¬j+1≤b (f j+1) := fun hu => by
          have := (cut (j+1) (f j+1) (by omega)).mpr hu
          omega
        omega
      have sign : (-1:ℤ)^j = (-1)^(f (f j+1)) := calc
        (-1:ℤ)^j = (-1)^(b (f j+1)) := by rw [endp]
        _ = _ := by rw [hb,pow_add,pow_mul]; norm_num
      rw [eq,h,recP,pow_succ,←sign]
      push_cast
      ring

theorem endpoint (f b : ℕ → ℕ) (P : ℕ → ℤ) (hf0 : f 0=0)
    (hb : ∀ j, b j=2*j+f j)
    (step : ∀ n, f (n+1)=f n ∨ f (n+1)=f n+1)
    (cut : ∀ n j, 0<j → (f n<j ↔ n≤b j))
    (recP : ∀ n, P (n+1)=P n+(-1)^(f (n+1))) (r : ℕ) :
    P (b (2*r)) = P (f (2*r)) := by
  simpa [pow_mul] using endpoint_all f b P hf0 hb step cut recP (2*r)

noncomputable def P (m : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 m, (-1) ^ f k

theorem P_step (n : ℕ) : P (n+1)=P n+(-1)^f (n+1) := by
  have sets : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold P
  rw [sets, Finset.sum_insert (by simp)]
  exact add_comm _ _

theorem b_even_endpoint (j : ℕ) : P (b (2*j)) = P (f (2*j)) :=
  endpoint f b P f_zero (fun _ => rfl) f_step f_cut P_step j

theorem zero_iff_endpoint (n : ℕ) :
    P n = 0 ↔ ∃ j, n = b (2*j) ∧ P (f (2*j)) = 0 := by
  have small (i : ℕ) : f i ≤ i := by
    induction i with
    | zero => simp [f_zero]
    | succ i ih => rcases f_step i with h | h <;> omega
  have descend (n : ℕ) : 0 ≤ P n ∧ (P n = 0 → ∃ j, n = b (2*j) ∧ P (f (2*j)) = 0) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · subst n
        refine ⟨by simp [P], fun _ => ⟨0, ?_, ?_⟩⟩
        · simp [b, f_zero]
        · simp [f_zero, P]
      let j := f n
      have hi : n ≤ b (j+1) := (f_cut n (j+1) (by omega)).mp (by dsimp [j]; omega)
      have lo : b j < n := by
        by_cases hj : j = 0
        · simpa [hj, b, f_zero] using Nat.pos_of_ne_zero hn
        · by_contra! h
          exact (Nat.lt_irrefl j) ((f_cut n j (by omega)).mpr h)
      have here := block_linearity f b P f_cut P_step j n lo.le hi
      have base : b j = 2*j+f j := rfl
      let r := j/2
      by_cases evenj : j%2 = 0
      · have hj : j = 2*r := by dsimp [r]; omega
        have e : P (b j) = P (f j) := hj ▸ b_even_endpoint r
        have pos := (ih (f j) (by omega)).1
        have sgn : (-1:ℤ)^j = 1 := by rw [hj,pow_mul]; norm_num
        rw [e, sgn, mul_one] at here
        exact ⟨by omega, fun h => (show False by omega).elim⟩
      · have hj : j = 2*r+1 := by dsimp [r]; omega
        have hj' : j+1 = 2*(r+1) := by omega
        have e : P (b (j+1)) = P (f (j+1)) := hj' ▸ b_even_endpoint (r+1)
        have pos := (ih (f (j+1)) (by have := small (j+1); omega)).1
        have right := block_linearity f b P f_cut P_step j (b (j+1)) (by omega) le_rfl
        have sgn : (-1:ℤ)^j = -1 := by rw [hj,pow_succ,pow_mul]; norm_num
        rw [sgn, mul_neg_one] at here
        rw [e, sgn, mul_neg_one] at right
        refine ⟨by omega, fun hz => ⟨r+1, ?_, ?_⟩⟩
        · rw [← hj']; omega
        · rw [← hj']; omega
  refine ⟨(descend n).2, ?_⟩
  rintro ⟨j, rfl, h⟩
  exact (b_even_endpoint j).trans h

theorem b_strictMono : StrictMono b := by
  have mf : Monotone f := monotone_nat_of_le_succ fun j => by
    rcases f_step j with h | h <;> omega
  intro i j h
  have hf := mf h.le
  change 2*i + f i < 2*j + f j
  omega

private theorem alpha_equation : alpha^2 + 2*alpha = 1 := by
  unfold alpha
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem alpha_four : 1 < 4*alpha := by
  by_contra! h
  have hs := alpha_bounds.1
  have hb : alpha * (1/4 - alpha) ≥ 0 := mul_nonneg hs.le (by linarith)
  nlinarith [alpha_equation]

private theorem b_floor (j : ℕ) : b j = ⌊(j:ℝ)*(2+alpha)⌋₊ := by
  rw [mul_add, mul_comm (j:ℝ) 2, add_comm, ← Nat.cast_ofNat (n:=2) (R:=ℝ), ← Nat.cast_mul,
    Nat.floor_add_natCast (mul_nonneg (Nat.cast_nonneg _) alpha_bounds.1.le)]
  simp [b,f,add_comm]

private theorem endpoint_error {u t : ℕ} (h : b (2*t) = u) :
    ∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧ (2:ℝ)*t = alpha*((u:ℝ)+d) := by
  rw [b_floor] at h
  have nonneg : 0 ≤ (↑(2*t):ℝ)*(2+alpha) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [alpha_bounds.1])
  have hs := (Nat.floor_eq_iff nonneg).mp h
  push_cast at hs
  let d := (2:ℝ)*t*(2+alpha) - u
  refine ⟨d, ?_, ?_, ?_⟩ <;> dsimp [d]
  · linarith [hs.1]
  · linarith [hs.2]
  · have q : alpha * (2+alpha) = 1 := by nlinarith [alpha_equation]
    linear_combination -(2*(t:ℝ))*q

/-- Each endpoint has precisely two preimages under the smaller even-index floor map. -/
theorem endpoint_inverse {u t : ℕ} (h : b (2*t) = u) (j : ℕ) :
    f (2*j) = u ↔ j = u+t ∨ j = u+t+1 := by
  obtain ⟨d, hd, hd', he⟩ := endpoint_error h
  have ha := alpha_bounds
  have haSq : 0 < alpha^2 := pow_pos ha.1 _
  have hnonneg := mul_nonneg haSq.le hd
  have hlt : alpha^2*d < alpha^2 := by simpa using mul_lt_mul_of_pos_left hd' haSq
  have hs : alpha^2 < 2*alpha := by linarith [alpha_equation, alpha_four]
  have center : (2:ℝ)*((u:ℝ)+t)*alpha = u+alpha^2*d := by
    linear_combination alpha*he + (u:ℝ)*alpha_equation
  rw [f, Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) ha.1.le)]
  push_cast
  constructor
  · rintro ⟨lo, hi⟩
    have lower : u+t ≤ j := by
      by_contra! h'
      have c : (j:ℝ)+1 ≤ (u:ℝ)+t := by exact_mod_cast (show j+1 ≤ u+t by omega)
      have k := mul_le_mul_of_nonneg_right c (show 0 ≤ 2*alpha by linarith [ha.1])
      nlinarith
    have upper : j ≤ u+t+1 := by
      by_contra! h'
      have c : (u:ℝ)+t+2 ≤ j := by exact_mod_cast (show u+t+2 ≤ j by omega)
      have k := mul_le_mul_of_nonneg_right c (show 0 ≤ 2*alpha by linarith [ha.1])
      nlinarith [alpha_four]
    omega
  · rintro (rfl | rfl) <;> push_cast <;> constructor <;> nlinarith [alpha_equation]

private theorem endpoint_children {u t : ℕ} (h : b (2*t) = u) :
    b (2*(u+t)) = 5*u + 4*t ∧ b (2*(u+t+1)) = 5*u + 4*t+4 := by
  have h0 := (endpoint_inverse h (u+t)).mpr (.inl rfl)
  have h1 := (endpoint_inverse h (u+t+1)).mpr (.inr rfl)
  simp only [b, h0, h1]
  omega

private theorem endpoint_ceil {u t : ℕ} (h : b (2*t) = u) :
    ⌈(u:ℝ)*(3+2*Real.sqrt 2)⌉ = (5*u+4*t : ℕ) := by
  obtain ⟨d, hd, hd', he⟩ := endpoint_error h
  have ha := alpha_bounds
  have hp : 0 < 2*alpha := by linarith [ha.1]
  have zero := mul_nonneg hp.le hd
  have lt : (2*alpha)*d < 2*alpha := by simpa using mul_lt_mul_of_pos_left hd' hp
  have eq : (u:ℝ)*(3+2*Real.sqrt 2) = 5*(u:ℝ)+4*(t:ℝ)-2*alpha*d := by
    unfold alpha at he ⊢
    linear_combination -2*he
  rw [Int.ceil_eq_iff, eq]
  push_cast
  constructor <;> linarith [ha.2]

/-- The zero and its even endpoint index, obtained by reading the binary digits of the index. -/
def positions : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let p := positions ((n+1)/2)
    (5*p.1+4*p.2+4*((n+1)%2), p.1+p.2+(n+1)%2)
termination_by n => n
decreasing_by omega

theorem positions_even (n : ℕ) :
    positions (2*n) = (5*(positions n).1+4*(positions n).2, (positions n).1+(positions n).2) := by
  cases n with
  | zero => simp [positions]
  | succ n =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, positions]
    rw [show (2*n+1+1)/2 = n+1 by omega, show (2*n+1+1)%2 = 0 by omega]
    simp

theorem positions_odd (n : ℕ) :
    positions (2*n+1) = (5*(positions n).1+4*(positions n).2+4,
      (positions n).1+(positions n).2+1) := by
  rw [positions, show (2*n+1)/2 = n by omega, show (2*n+1)%2 = 1 by omega]

theorem positions_valid (n : ℕ) : b (2*(positions n).2) = (positions n).1 ∧ P (positions n).1 = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases n0 : n = 0
    · subst n; simp [positions, b, f_zero, P]
    let k := n/2
    have hk : k < n := by dsimp [k]; omega
    obtain ⟨hb, hz⟩ := ih k hk
    obtain ⟨h0, h1⟩ := endpoint_children hb
    have f0 := (endpoint_inverse hb ((positions k).1+(positions k).2)).mpr (.inl rfl)
    have f1 := (endpoint_inverse hb ((positions k).1+(positions k).2+1)).mpr (.inr rfl)
    by_cases even : n%2 = 0
    · have e : n = 2*k := by dsimp [k]; omega
      rw [e, positions_even]
      exact ⟨h0, (zero_iff_endpoint _).mpr ⟨_, h0.symm, by rw [f0]; exact hz⟩⟩
    · have e : n = 2*k+1 := by dsimp [k]; omega
      rw [e, positions_odd]
      exact ⟨h1, (zero_iff_endpoint _).mpr ⟨_, h1.symm, by rw [f1]; exact hz⟩⟩

theorem positions_complete (u : ℕ) (h : P u = 0) : ∃ i, (positions i).1 = u := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases u0 : u = 0
    · subst u; exact ⟨0, by simp [positions]⟩
    obtain ⟨j, hu, hz⟩ := (zero_iff_endpoint u).mp h
    have j0 : j ≠ 0 := by intro he; simp [he, b, f_zero] at hu; exact u0 hu
    have small : f (2*j) < u := by rw [hu]; change f (2*j) < 2*(2*j)+f (2*j); omega
    obtain ⟨i, hi⟩ := ih _ small hz
    have valid := (positions_valid i).1
    have e : f (2*j) = (positions i).1 := hi.symm
    rcases (endpoint_inverse valid j).mp e with e | e
    · refine ⟨2*i, ?_⟩
      rw [positions_even, hu, e]
      exact (endpoint_children valid).1.symm
    · refine ⟨2*i+1, ?_⟩
      rw [positions_odd, hu, e]
      exact (endpoint_children valid).2.symm

theorem positions_order : StrictMono (fun n => (positions n).1) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let k := n/2
    by_cases even : n%2 = 0
    · have e : n = 2*k := by dsimp [k]; omega
      rw [e, positions_even, positions_odd]
      simp
    · have e : n = 2*k+1 := by dsimp [k]; omega
      have hk : k < n := by dsimp [k]; omega
      have inc := ih k hk
      have ht : (positions k).2 ≤ (positions (k+1)).2 := by
        by_contra! ht
        have inc' := b_strictMono (show 2*(positions (k+1)).2 < 2*(positions k).2 by omega)
        rw [(positions_valid k).1, (positions_valid (k+1)).1] at inc'
        omega
      rw [e, positions_odd, show 2*k+1+1 = 2*(k+1) by omega, positions_even]
      change 5*(positions k).1+4*(positions k).2+4 < 5*(positions (k+1)).1+4*(positions (k+1)).2
      omega

/-- The increasing enumeration of all zero positions obeys the ceiling recurrence in A348299.
The enumeration here starts at index zero, with values `0, 4, 24, 28, …`. -/
theorem ordered_zero_recurrence :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ m, P m = 0 ↔ ∃ n, a n = m) ∧ a 0 = 0 ∧
      ∀ n, (a (2*n) : ℤ) = ⌈(a n : ℝ)*(3+2*Real.sqrt 2)⌉ ∧ a (2*n+1) = a (2*n)+4 := by
  refine ⟨fun n => (positions n).1, positions_order, ?_, by simp [positions], ?_⟩
  · exact fun m => ⟨positions_complete m, by rintro ⟨n, rfl⟩; exact (positions_valid n).2⟩
  · intro n
    dsimp only
    constructor
    · rw [positions_even, endpoint_ceil (positions_valid n).1]
    · rw [positions_even, positions_odd]

/-- The OEIS indexing starts at 1. -/
def oeis (n : ℕ) : ℕ := (positions (n-1)).1

theorem oeis_recurrence (n : ℕ) (hn : 1 ≤ n) :
    (oeis (2*n-1) : ℤ) = ⌈(oeis n : ℝ)*(3+2*Real.sqrt 2)⌉ ∧
      oeis (2*n) = oeis (2*n-1)+4 := by
  have h0 : 2*n-1-1 = 2*(n-1) := by omega
  have h1 : 2*n-1 = 2*(n-1)+1 := by omega
  unfold oeis
  constructor
  · rw [h0, positions_even, endpoint_ceil (positions_valid (n-1)).1]
  · rw [h0, h1, positions_even, positions_odd]

private def shift (v : ℕ × ℕ) : ℕ × ℕ := (5*v.1+4*v.2, v.1+v.2)

private def pairAdd (v w : ℕ × ℕ) : ℕ × ℕ := (v.1+w.1, v.2+w.2)

private theorem shift_add (v w : ℕ × ℕ) : shift (pairAdd v w) = pairAdd (shift v) (shift w) := by
  apply Prod.ext <;> simp only [shift, pairAdd] <;> omega

/-- Place values for binary digit positions in the zero enumeration. -/
def weight (i : ℕ) : ℕ := ((shift^[i]) (4,1)).1

theorem weight_recurrence (i : ℕ) : weight (i+2) + weight i = 6 * weight (i+1) := by
  unfold weight
  rw [show i+2 = (i+1)+1 by omega]
  simp only [Function.iterate_succ_apply', shift]
  omega

theorem weight_initial : weight 0 = 4 ∧ weight 1 = 24 := by decide

/-- The recurrence and initial values for OEIS A001109. -/
def a001109 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => 6*a001109 (n+1)-a001109 n

theorem weight_eq_four_a001109 (n : ℕ) : weight n = 4*a001109 (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | n+2 =>
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      have recur := weight_recurrence n
      rw [show n+2+1 = (n+1)+2 by omega, a001109]
      omega

/-- Interpret a binary digit list, with its least significant digit first. -/
def binaryIndex : List Bool → ℕ
  | [] => 0
  | false :: ds => 2 * binaryIndex ds
  | true :: ds => 2 * binaryIndex ds + 1

def weightedDigits (i : ℕ) : List Bool → ℕ
  | [] => 0
  | false :: ds => weightedDigits (i+1) ds
  | true :: ds => weight i + weightedDigits (i+1) ds

private def digitPairs (v : ℕ × ℕ) : List Bool → ℕ × ℕ
  | [] => (0,0)
  | false :: ds => digitPairs (shift v) ds
  | true :: ds => pairAdd v (digitPairs (shift v) ds)

private theorem shift_digitPairs (v : ℕ × ℕ) (ds : List Bool) :
    shift (digitPairs v ds) = digitPairs (shift v) ds := by
  induction ds generalizing v with
  | nil => rfl
  | cons d ds ih =>
    cases d
    · exact ih (shift v)
    · simp only [digitPairs, shift_add, ih]

private theorem positions_digits (ds : List Bool) :
    positions (binaryIndex ds) = digitPairs (4,1) ds := by
  induction ds with
  | nil => simp [binaryIndex, positions, digitPairs]
  | cons d ds ih =>
    cases d
    · rw [binaryIndex, positions_even, ih, digitPairs, ← shift_digitPairs]
      rfl
    · rw [binaryIndex, positions_odd, ih, digitPairs, ← shift_digitPairs]
      apply Prod.ext <;> simp only [pairAdd, shift] <;> omega

private theorem digitPairs_first (ds : List Bool) (i : ℕ) :
    (digitPairs ((shift^[i]) (4,1)) ds).1 = weightedDigits i ds := by
  induction ds generalizing i with
  | nil => rfl
  | cons d ds ih =>
    cases d
    · simp only [digitPairs, weightedDigits, ← Function.iterate_succ_apply']
      exact ih (i+1)
    · simp only [digitPairs, weightedDigits, pairAdd, ← Function.iterate_succ_apply', ih, weight]

/-- The binary place-value formula for any list of digits of the zero-based index. -/
theorem binary_formula (ds : List Bool) : (positions (binaryIndex ds)).1 = weightedDigits 0 ds := by
  rw [positions_digits]
  exact digitPairs_first ds 0

theorem oeis_binary_formula (ds : List Bool) :
    oeis (binaryIndex ds+1) = weightedDigits 0 ds := by
  simpa only [oeis, Nat.add_sub_cancel] using binary_formula ds

end A348299
