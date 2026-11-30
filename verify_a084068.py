from math import isqrt


def pell_first_visits(length):
    p, q = 0, 1
    result = []
    for m in range(length):
        result.append(p if m % 2 == 0 else q)
        p, q = p + q, 2 * p + q
    return result


def alternating_recurrence(length):
    result = [0, 1]
    for m in range(2, length):
        multiplier = 2 if m % 2 == 0 else 4
        result.append(multiplier * result[-1] - result[-2])
    return result[:length]


def verify(limit):
    expected = pell_first_visits(50)
    assert expected == alternating_recurrence(len(expected))
    assert expected[-1] > limit
    assert expected[:10] == [0, 1, 2, 7, 12, 41, 70, 239, 408, 1393]
    predicted = {height: n for height, n in enumerate(expected) if n <= limit}

    visits = {0: 0}
    height = 0
    for n in range(1, limit + 1):
        floor_value = isqrt(2 * n * n) - n
        height += -1 if floor_value % 2 else 1
        visits.setdefault(height, n)

    assert visits == predicted
    print(f"All first visits through time {limit:,} agree, for heights 0 through {max(visits)}.")
    print("The Pell formula and alternating recurrence agree through height 49.")


if __name__ == "__main__":
    verify(1_000_000)
