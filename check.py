"""Cross-check the arithmetic reductions. These tests are separate from the proof."""
from math import comb, gcd

def primes(u):
    return [p for p in range(2, u + 1)
            if all(p % i for i in range(2, p))]

def digit_sum(n, q):
    total = 0
    while n:
        n, r = divmod(n, q)
        total += r
    return total

def valuation(n, q):
    assert n > 0
    v = 0
    while n % q == 0:
        n //= q
        v += 1
    return v

def via_digits(m, p):
    b = m
    for j in range(1, m // 2 + 1):
        d = 1
        for q in primes(m):
            if m % q:
                continue
            delta = (digit_sum(j*p, q) + digit_sum((m-j)*p, q)
                     - digit_sum(m*p, q))
            assert delta >= 0 and delta % (q-1) == 0
            d *= q ** min(valuation(m, q), delta // (q-1))
        b = min(b, d)
    return b

def direct(n):
    return min(gcd(n, comb(n, k)) for k in range(2, n // 2 + 1))

def main():
    checks = upper = 0
    for p in primes(47):
        for m in range(2, min(p, 14)):
            assert via_digits(m, p) == direct(m*p)
            checks += 1
    for p in primes(251):
        a = p.bit_count() + 1
        m = 2 ** a
        if m < p:
            k = m*p // 2
            c = comb(m*p, k)
            assert valuation(c, 2) == a-1
            assert gcd(m*p, c) == m//2
            upper += 1
    assert upper > 0 and checks > 0
    print(f"{checks} exact minima and {upper} central obstructions checked.")

if __name__ == "__main__":
    main()
