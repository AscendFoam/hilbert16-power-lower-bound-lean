"""Check the accompanying 367-root certificate using only Python 3 integers.

Run python3 verify_template.py hilbert16_367_roots.json. Each [m,e] denotes
m * 2**e. Each interval [lo, hi] in this program represents [lo/S, hi/S].
The template is H(z) = F(z)-F(-z), where
F(z) = exp(a*z) * (gamma + sum(alpha*exp(-b*exp(z)))).
"""
import json
import sys
from pathlib import Path

BITS = 960
S = 1 << BITS
ZERO = 0


def ceil_div(n, d):
    return -((-n) // d)


def dyadic(pair):
    m, e = pair
    if not isinstance(m, int) or not isinstance(e, int):
        raise ValueError("Non-integer dyadic coefficient")
    e += BITS
    if e >= 0:
        return m << e, m << e
    return m // (1 << -e), ceil_div(m, 1 << -e)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def neg(x):
    return -x[1], -x[0]


def sub(x, y):
    return add(x, neg(y))


def mul(x, y):
    products = (x[0]*y[0], x[0]*y[1], x[1]*y[0], x[1]*y[1])
    return min(products) // S, ceil_div(max(products), S)


def exp_at(x):
    """Outward bounds for exp(x/S), in units of 1/S."""
    if x == 0:
        return S, S
    if x <= -BITS*S:
        # e > 2 gives exp(-BITS) < 1/S.
        return 0, 1

    # t = |x| / (S * 2**r) < 2**(-20).
    magnitude = abs(x)
    r = max(0, magnitude.bit_length() - (BITS-20))
    denominator = S << r
    term_lo = term_hi = lo = hi = S
    k = 0
    while term_hi > 1:
        k += 1
        term_lo = (term_lo * magnitude) // (denominator * k)
        term_hi = ceil_div(term_hi * magnitude, denominator * k)
        lo += term_lo
        hi += term_hi
    # The first unadded term is <= t times the last one. In units of 1/S
    # the entire unadded tail is <= term_hi*t/(1-t) < 1.
    hi += 1
    if x < 0:
        lo, hi = S*S // hi, ceil_div(S*S, lo)
    for _ in range(r):
        lo, hi = lo*lo // S, ceil_div(hi*hi, S)
    return lo, hi


def exp_interval(x):
    if x[0] == x[1]:
        return exp_at(x[0])
    return exp_at(x[0])[0], exp_at(x[1])[1]


def strict_sign(x):
    if x[0] > 0:
        return 1
    if x[1] < 0:
        return -1
    raise ValueError(f"Unable to separate a sign from zero: {x}")


def verify(path):
    data = json.loads(path.read_text(encoding="utf-8"))
    a, gamma = dyadic(data["a"]), dyadic(data["gamma"])
    pairs = [(dyadic(co), dyadic(b)) for co, b in data["pairs"]]
    if len(pairs) != 49 or min(a[0], gamma[0]) <= 0 or any(min(co[0], b[0]) <= 0 for co, b in pairs):
        raise ValueError("Expected 49 strictly positive pairs, and positive a and gamma")

    def evaluate_f(z, derivative):
        exp_z = exp_interval(z)
        total = mul(gamma, a) if derivative else gamma
        for coefficient, b in pairs:
            t = mul(b, exp_z)
            term = mul(coefficient, exp_interval(neg(t)))
            if derivative:
                term = mul(term, sub(a, t))
            total = add(total, term)
        return mul(total, exp_interval(mul(a, z)))

    def evaluate_h(z, derivative=False):
        plus, reflected = evaluate_f(z, derivative), evaluate_f(neg(z), derivative)
        return add(plus, reflected) if derivative else sub(plus, reflected)

    origin_sign = strict_sign(evaluate_h((ZERO, ZERO), True))
    if origin_sign != -1 or len(data["roots"]) != 183:
        raise ValueError("Expected H'(0) < 0 and 183 positive-root brackets")
    previous_right = ZERO
    for i, (left, right) in enumerate(data["roots"], start=1):
        lo, hi = dyadic(left), dyadic(right)
        if not (previous_right < lo[0] <= lo[1] < hi[0] <= hi[1] < 22*S):
            raise ValueError(f"Invalid or overlapping bracket {i}")
        left_sign = strict_sign(evaluate_h(lo))
        right_sign = strict_sign(evaluate_h(hi))
        derivative_sign = strict_sign(evaluate_h((lo[0], hi[1]), True))
        if left_sign != -right_sign or derivative_sign != right_sign:
            raise ValueError(f"Bracket {i} fails the simple-zero test")
        previous_right = hi[1]
    count = len(data["roots"])
    print(f"Verified {count} distinct simple positive roots in (0,22).")
    print(f"Sign of H'(0): {origin_sign:+d}. Odd symmetry gives at least {2*count+1} distinct simple roots.")


if __name__ == "__main__":
    verify(Path(sys.argv[1]))
