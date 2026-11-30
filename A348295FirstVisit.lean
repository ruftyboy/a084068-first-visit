import A348299Recurrence

/-! The first visits in A348295, conjectured by Jianing Song in A084068.
We reuse only the walk and its run-endpoint identities from A348299Recurrence. -/

namespace A348295

open A348299

/-- The walk first reaches height `m` at time `u`. -/
def First (m u : ℕ) : Prop := P u = m ∧ ∀ n < u, P n < m

private theorem odd_endpoint (r : ℕ) (hr : r % 2 = 1) : P (b r) = P (f r) + 2 := by
  have h := endpoint_all f b P f_zero (fun _ => rfl) f_step f_cut P_step r
  have sign : (-1 : ℤ)^r = -1 := by
    rw [show r = 2*(r/2)+1 by omega, pow_succ, pow_mul]
    norm_num
  rw [sign] at h
  omega

private theorem first_lift {m u r : ℕ} (h : First m u) (hr : r % 2 = 1)
    (hfr : f r = u) (before : ∀ j < r, j % 2 = 1 → f j < u) :
    First (m+2) (b r) := by
  obtain ⟨hit, below⟩ := h
  have peak : P (b r) = (m : ℤ)+2 := by rw [odd_endpoint r hr, hfr, hit]
  refine ⟨by exact_mod_cast peak, ?_⟩
  intro n hn
  by_cases hz : n = 0
  · subst n
    simp [P]
    omega
  let j := f n
  have right : n ≤ b (j+1) := (f_cut n (j+1) (by omega)).mp (Nat.lt_succ_self j)
  have left : b j < n := by
    by_cases hj : j = 0
    · simpa [hj, b, f_zero] using Nat.pos_of_ne_zero hz
    · by_contra! hh
      exact (Nat.lt_irrefl j) ((f_cut n j (by omega)).mpr hh)
  have jr : j < r := b_strictMono.lt_iff_lt.mp (left.trans hn)
  have walk := block_linearity f b P f_cut P_step j n left.le right
  by_cases hj : j%2 = 0
  · have sgn : (-1:ℤ)^j = 1 := by
      rw [show j = 2*(j/2) by omega, pow_mul]
      norm_num
    rw [sgn, mul_one] at walk
    have endpointLine := block_linearity f b P f_cut P_step j (b (j+1))
      (b_strictMono (Nat.lt_succ_self j)).le le_rfl
    rw [sgn,mul_one] at endpointLine
    by_cases hlast : j+1 = r
    · rw [hlast, peak] at endpointLine
      omega
    · have jo : (j+1)%2 = 1 := by omega
      have hsmall := below (f (j+1)) (before (j+1) (by omega) jo)
      rw [odd_endpoint (j+1) jo] at endpointLine
      omega
  · have jo : j%2 = 1 := by omega
    have sgn : (-1:ℤ)^j = -1 := by
      rw [show j = 2*(j/2)+1 by omega, pow_succ, pow_mul]
      norm_num
    rw [sgn, mul_neg_one, odd_endpoint j jo] at walk
    have hsmall := below (f j) (before j jr jo)
    omega

private theorem alpha_eq : alpha^2 + 2*alpha = 1 := by
  unfold alpha
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- For an odd endpoint `u = b r`, the first odd floor preimage is `2*u+r`. -/
private theorem next_endpoint {u r : ℕ} (hr : r % 2 = 1) (hu : b r = u) :
    f (2*u+r) = u ∧ ∀ j < 2*u+r, j % 2 = 1 → f j < u := by
  have ha := alpha_bounds
  let d := (r:ℝ)*alpha - f r
  have hd : 0 ≤ d := sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) ha.1.le))
  have hd' : d < 1 := by
    dsimp [d,f]
    linarith [Nat.lt_floor_add_one ((r:ℝ)*alpha)]
  have he : (r:ℝ) = alpha*((u:ℝ)+d) := by
    have hcast : (u:ℝ) = 2*(r:ℝ)+(f r:ℝ) := by exact_mod_cast hu.symm
    have hd2 : (u:ℝ)+d = (r:ℝ)*(2+alpha) := by dsimp [d]; linarith
    rw [hd2]
    linear_combination -(r:ℝ)*alpha_eq
  have center : ((2*u+r:ℕ):ℝ)*alpha = (u:ℝ)+alpha^2*d := by
    push_cast
    linear_combination alpha*he + (u:ℝ)*alpha_eq
  have hp := pow_pos ha.1 2
  have hlo := mul_nonneg hp.le hd
  have hhi : alpha^2*d < alpha^2 := by simpa using mul_lt_mul_of_pos_left hd' hp
  have hs : alpha^2 < 2*alpha := by
    nlinarith [mul_pos ha.1 (show 0 < 2-alpha by linarith)]
  constructor
  · rw [f, Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) ha.1.le), center]
    constructor <;> linarith
  · intro j hj hjo
    have hle : (j:ℝ)+2 ≤ ((2*u+r:ℕ):ℝ) := by
      exact_mod_cast (show j+2 ≤ 2*u+r by omega)
    have step := mul_le_mul_of_nonneg_right hle ha.1.le
    rw [f, Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) ha.1.le)]
    linarith

private theorem record_step {m u r : ℕ} (h : First m u)
    (hr : r%2 = 1) (hu : b r = u) :
    First (m+2) (5*u+2*r) ∧ (2*u+r)%2 = 1 ∧ b (2*u+r) = 5*u+2*r := by
  obtain ⟨fnew, before⟩ := next_endpoint hr hu
  have hodd : (2*u+r)%2 = 1 := by omega
  have endpoint : b (2*u+r) = 5*u+2*r := by simp only [b, fnew]; omega
  exact ⟨endpoint ▸ first_lift h hodd fnew before, hodd, endpoint⟩

private theorem f_one : f 1 = 0 := by
  have ha := alpha_bounds
  rw [f, Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) ha.1.le)]
  push_cast
  constructor <;> linarith

private theorem f_three : f 3 = 1 := by
  have ha := alpha_bounds
  have h := mul_nonneg ha.1.le (show 0 ≤ 1/2-alpha by linarith)
  rw [f, Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) ha.1.le)]
  push_cast
  constructor <;> nlinarith [alpha_eq]

private theorem first_zero : First 0 0 := by simp [First,P]

private theorem first_one : First 1 1 := by
  have hit : P 1 = 1 := by simp [f_one,P]
  refine ⟨hit, ?_⟩
  intro n hn
  have hn0 : n = 0 := by omega
  simp [hn0, P]

private theorem first_two : First 2 2 := by
  have endpoint : b 1 = 2 := by simp [b,f_one]
  have h := first_lift first_zero (r:=1) (by decide) f_one (by omega)
  rw [endpoint] at h
  exact h

private theorem first_three : First 3 7 := by
  have endpoint : b 3 = 7 := by simp [b,f_three]
  have before (j : ℕ) (hj : j < 3) (ho : j%2 = 1) : f j < 1 := by
    have : j = 1 := by omega
    simp [this,f_one]
  exact endpoint ▸ first_lift first_one (r:=3) (by decide) f_three before

/-- Pell and companion Pell numbers, with initial pairs (0,1), (1,1).
Both components satisfy the usual recurrence `a(n+2)=2*a(n+1)+a(n)`. -/
def pellPair : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | n+1 => ((pellPair n).1+(pellPair n).2, 2*(pellPair n).1+(pellPair n).2)

theorem pellPair_recurrence (n : ℕ) :
    (pellPair (n+2)).1 = 2*(pellPair (n+1)).1+(pellPair n).1 ∧
    (pellPair (n+2)).2 = 2*(pellPair (n+1)).2+(pellPair n).2 := by
  simp only [pellPair]
  omega

private theorem pell_step (n : ℕ) :
    pellPair (n+2) = (3*(pellPair n).1+2*(pellPair n).2,
      4*(pellPair n).1+3*(pellPair n).2) := by
  simp only [pellPair]
  apply Prod.ext <;> simp <;> omega

private theorem even_records (k : ℕ) :
    let p := pellPair (2*k+2)
    First (2*k+2) p.1 ∧ ∃ r, r%2 = 1 ∧ b r = p.1 ∧ r+p.1 = p.2 := by
  induction k with
  | zero => exact ⟨first_two,1,by decide,by simp [b,f_one,pellPair],by decide⟩
  | succ k ih =>
    dsimp at ih ⊢
    rcases ih with ⟨hf,r,hr,hb,rel⟩
    have h := record_step hf hr hb
    rw [show 2*(k+1)+2 = (2*k+2)+2 by omega, pell_step]
    dsimp
    have he : 5*(pellPair (2*k+2)).1+2*r =
        3*(pellPair (2*k+2)).1+2*(pellPair (2*k+2)).2 := by omega
    rw [he] at h
    exact ⟨h.1,_,h.2.1,h.2.2,by omega⟩

private theorem odd_records (k : ℕ) :
    let p := pellPair (2*k+3)
    First (2*k+3) p.2 ∧ ∃ r, r%2 = 1 ∧ b r = p.2 ∧ r+p.2 = 2*p.1 := by
  induction k with
  | zero => exact ⟨first_three,3,by decide,by simp [b,f_three,pellPair],by decide⟩
  | succ k ih =>
    dsimp at ih ⊢
    rcases ih with ⟨hf,r,hr,hb,rel⟩
    have h := record_step hf hr hb
    rw [show 2*(k+1)+3 = (2*k+3)+2 by omega, pell_step]
    dsimp
    have he : 5*(pellPair (2*k+3)).2+2*r =
        4*(pellPair (2*k+3)).1+3*(pellPair (2*k+3)).2 := by omega
    rw [he] at h
    exact ⟨h.1,_,h.2.1,h.2.2,by omega⟩

/-- The exact formula of Jianing Song for the first occurrence of each height. -/
theorem first_visit (m : ℕ) :
    First m (if m%2 = 0 then (pellPair m).1 else (pellPair m).2) := by
  by_cases he : m%2 = 0
  · rw [if_pos he]
    by_cases h : m = 0
    · subst m
      exact first_zero
    · obtain ⟨k,hk⟩ : ∃ k, m = 2*k+2 := ⟨(m-2)/2, by omega⟩
      subst m
      exact (even_records k).1
  · rw [if_neg he]
    by_cases h : m = 1
    · subst m
      exact first_one
    · obtain ⟨k,hk⟩ : ∃ k, m = 2*k+3 := ⟨(m-3)/2, by omega⟩
      subst m
      exact (odd_records k).1

/-- A084068 extended to index zero. -/
def recordIndex (m : ℕ) : ℕ :=
  if m%2 = 0 then (pellPair m).1 else (pellPair m).2

theorem recordIndex_initial : recordIndex 0 = 0 ∧ recordIndex 1 = 1 ∧ recordIndex 2 = 2 := by
  decide

theorem recordIndex_even (k : ℕ) :
    recordIndex (2*k+2) + recordIndex (2*k) = 2*recordIndex (2*k+1) := by
  simp only [recordIndex, if_pos (by omega : (2*k+2)%2 = 0),
    if_pos (by omega : (2*k)%2 = 0), if_neg (by omega : ¬ (2*k+1)%2 = 0), pellPair]
  omega

theorem recordIndex_odd (k : ℕ) :
    recordIndex (2*k+3) + recordIndex (2*k+1) = 4*recordIndex (2*k+2) := by
  simp only [recordIndex, if_neg (by omega : ¬ (2*k+3)%2 = 0),
    if_neg (by omega : ¬ (2*k+1)%2 = 0), if_pos (by omega : (2*k+2)%2 = 0), pellPair]
  omega

/-- The denominator recurrence of the A084068 ordinary generating function. -/
theorem recordIndex_four (m : ℕ) :
    recordIndex (m+4) + recordIndex m = 6*recordIndex (m+2) := by
  have h₁ : (m+2)%2 = m%2 := by omega
  have h₂ : (m+4)%2 = m%2 := by omega
  have h₄ : m+4 = (m+2)+2 := by omega
  by_cases h : m%2 = 0 <;>
    simp only [recordIndex, h₁, h₂, h, if_true, if_false] <;>
    rw [h₄, pell_step, pell_step] <;>
    dsimp <;> omega

theorem recordIndex_three : recordIndex 3 = 7 := by decide

/-- A084068(m) is the least time at which A348295 equals m. -/
theorem recordIndex_isLeast (m : ℕ) : IsLeast {n | P n = (m : ℤ)} (recordIndex m) := by
  obtain ⟨hit, before⟩ := first_visit m
  refine ⟨hit, ?_⟩
  intro n hn
  change P n = (m : ℤ) at hn
  exact le_of_not_gt fun h => (ne_of_lt (before n h)) hn

#print axioms first_visit
#print axioms recordIndex_isLeast
#print axioms recordIndex_four

end A348295
