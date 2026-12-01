# Proof

## Reducing the path relations

Delete one apex as sink. Write a for the other apex, xᵢ for each path generator, x = x₀ and t = a − 2x. At an endpoint repeat the nearest path vertex in place of a missing neighbor. Every path relation then reads

    4xᵢ − xᵢ₋₁ − xᵢ₊₁ − a = 0.

The apex relation reads (n + 1)a − Σxᵢ = 0. Starting at the first endpoint gives xᵢ = x − Sᵢt, where S₀ = 0, S₁ = 1 and Sᵢ₊₂ = 4Sᵢ₊₁ − Sᵢ + 1. At the last endpoint this gives Dt = 0, with D = Sₙ − Sₙ₋₁ = Uₙ. The apex relation becomes Lx + Bt = 0 for L = n + 2 and B = n + 1 + ΣSᵢ, with 0 ≤ i < n. Conversely these two relations give every original firing relation by substitution, so the operations preserve the integral cokernel.

## The Smith factors

Induction in the recurrence gives 2B = L + D. Thus g = gcd(L,B) divides D. Write L = gℓ and B = gb and take integers u,v such that uℓ + vb = 1. The integral change of generators

    E = ℓx + bt,       H = −vx + ut
    x = uE − bH,       t = vE + ℓH

has determinant one. The first relation is gE = 0. Since g divides D, the second relation becomes ℓDH = 0. This gives invariant factors g and ℓD, with g dividing ℓD. The group order is LD. The n − 1 path generators eliminated with unit pivots account for the remaining unit entries. Substitution at n = 2 and 3 gives (4,4) and (5,15), respectively.

## Why the prime hypothesis forces cyclicity

Suppose n ≥ 4 and n or n + 2 is prime. It suffices to show gcd(n + 2,Uₙ) = 1. A common prime p cannot equal 2 because n is odd. Modulo 3 the recurrence gives Uₙ = −n(−1)ⁿ. If 3 divides n + 2, this residue is nonzero.

For p ≥ 5 choose s with s² = 3 in an algebraic closure of the field with p elements. The roots a = 2 + s and b = 2 − s are distinct, ab = 1, and

    (a − b)Uⱼ = aʲ − bʲ.

Let d be the multiplicative order of a/b. If p divides Uₙ then d divides n and d > 1. Frobenius sends s to s or −s, hence sends a/b to itself or its inverse. Consequently d divides p − 1 or p + 1.

If n is prime, d = n, so p ≥ n − 1. A divisor p of n + 2 this large must be n + 2 itself. If n + 2 is prime this conclusion is immediate. In both cases d divides n and either n + 1 or n + 3, forcing d to divide 3. Then p divides U₃ = 15, contradicting p = n + 2 ≥ 6. Hence g = 1 and the group is cyclic.

## Formal statements

The module defines the sandpile group as the quotient of the free abelian group on the nonsink vertices by their firing relations. `TamimiSandpile.invariant_factors` gives the product of cyclic groups and divisibility of the factors for every positive path order. `TamimiArithmetic.prime_coprime` supplies the arithmetic step. `TamimiSandpile.prime_type` identifies the group with a single cyclic group. `TamimiSandpile.prime_cyclic_and_order`, `TamimiSandpile.boundary_types`, `TamimiSandpile.boundary_noncyclic` and `TamimiSandpile.cyclic_iff` give the prime-family classification and both exceptions. [Lean source](../../lean/SolvedConjectures/TamimiSandpile5218.lean)

Conjecture 5.2.18 states the prime condition without a lower cutoff. Theorem 2.3 of the earlier paper on joins already gives the two-factor structure for n ≥ 4. The presentation above derives those factors independently and proves the prime criterion. [Thesis](https://repository.essex.ac.uk/33230/) · [Structural theorem](https://arxiv.org/abs/1008.2610)
