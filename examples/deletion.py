"""Exact arithmetic for Section 11. Supply an odd m in decimal, e.g. 29645.

Trial division is intended for small examples. The completion check is
independent of the proposed size inequalities. No external packages required.
"""
from fractions import Fraction
from math import gcd, isqrt, prod
import argparse


def factors(n):
    if n < 1:
        raise ValueError('expected a positive integer')
    result = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            result[d] = result.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        result[n] = 1
    return result


def sigma(powers):
    return prod((p**(a+1)-1)//(p-1) for p, a in powers.items())


def inspect(m):
    if m <= 1 or not m % 2:
        raise ValueError('m must be odd and greater than one')
    f = factors(m)
    sm = sigma(f)
    I = Fraction(sm, m)
    D, H = I.denominator, m//prod(f)
    data = dict(m=m, factorization=f, I=str(I), D=D, H=H)
    if I < 2 and sm % 4:
        data['denominator_conjecture_holds_here'] = H <= 10**45 * D**3
    odd = [p for p, a in f.items() if a % 2]
    if (len(odd) != 1 or len(f) < 3 or odd[0] % 4 != 1 or
            f[odd[0]] % 4 != 1 or not Fraction(4,3) < I < 2):
        data['in_section_11_domain'] = False
        return data
    Q = odd[0]
    A = I.numerator // 2
    regular = {p:a for p,a in f.items() if p != Q}
    b = min(p**a for p,a in regular.items())
    E = sum(a for a in regular.values() if a >= 4)
    square = isqrt(A)**2 == A
    data.update(in_section_11_domain=True, Q=Q, A=A, b=b, E=E,
                square_numerator=square, square_conjecture_counterexample=square and A < b)
    if square and A > 1 and gcd(m,A) == 1:
        fa = factors(A)
        if len(fa) == 1:
            data['candidate_regular_component'] = A
            data['sigma_of_candidate'] = sigma(fa)
            data['perfect_completion'] = D == sigma(fa)
            assert data['perfect_completion'] == (sm*sigma(fa) == 2*m*A)
    return data


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('m', type=int, nargs='?', default=29645)
    for name, value in inspect(parser.parse_args().m).items():
        print(f'{name} = {value}')
