# General log prismatic theory: proofs

This file contains the statements and proofs for the general theory of log prisms, in the order in which they are to be formalized. It is written for the prisms of Tau Ceti, so for F = ℚ_p, and it uses its definitions of δ-rings, δ_log-structures, prisms and prelog prisms. Statements marked ✔ are proved in Lean; the names are in section 4 for stages 1 and 2, in 5.14 for stage 3, in 6.13 for stage 4, in 7.12 for stage 5, in 8.14 for stage 6, in 9.15 for stage 7, in 10.13 for stage 8 and in 11.17 for the first part of stage 9 (11.1 to 11.10). In section 11 the parts 11.11 to 11.15 are on paper only.

The Lean library imports only Mathlib and Tau Ceti.

The theory of the site and its crystals over an affine base has seven stages. Stage 8 is cohomology, and stage 9 is the theory over formal schemes that are not affine. Stage 1 is section 1, stage 2 is section 2, stage 3 is section 5, stage 4 is section 6, stage 5 is section 7, stage 6 is section 8, stage 7 is section 9, stage 8 is section 10, stage 9 is section 11 and stage 10, the crystalline comparison, is section 12. The numbers are not in the order of the stages, so that those in the Lean files stay valid.

| Stage | Content | Needs |
|---|---|---|
| 1 | log rings, the associated log ring, δ_log on it | Tau Ceti |
| 2 | the category of prelog prisms, trivial log structures, strict maps, flat base change | 1 |
| 3 | the prismatic site without log structures; crystals and F-crystals for any category of prisms | Tau Ceti |
| 4 | log prisms over a chart P → R | 2 |
| 5 | the strict log site over a chart: covering objects, their self-coproducts, crystals and descent data | 3, 4 |
| 6 | log structures as sheaves on the étale site of Spf A, log prisms | 1, comparison with 4 |
| 7 | the general log site and log F-crystals | 5, 6 |
| 8 | cohomology on all these sites, by Čech complexes; relative sites | 3, 5, 7 |
| 9 | the log site over a p-adic formal scheme, its étale site, comparison with the strict site of [DLMS] | 7 |
| 10 | the crystalline comparison over prisms with the ideal (p), and the log de Rham complex; on paper only | 5, 8 |

References:

- [K1] T. Koshikawa, *Logarithmic prismatic cohomology I*, arXiv:2007.14037.
- [BS] B. Bhatt, P. Scholze, *Prisms and prismatic cohomology*, arXiv:1905.08229.
- [IV] The roadmap PrismaticCohomologyPartIV of Tau Ceti.

**Conventions.** Rings and monoids are commutative. Monoids are written multiplicatively, with unit 1, except ℕ^N, whose basis elements are e_j. A^× is the group of units of A. No cancellation is assumed in a monoid. p is a prime, and a δ-ring is meant with respect to p, with φ(a) = a^p + pδ(a).

## 1. Log rings

**1.1 ✔ (definition).** A *prelog ring* (A, M, α) is a ring A with a monoid M and a homomorphism α: M → (A, ·). A map (A, M, α) → (B, N, β) is a pair (f, h) of a ring map f: A → B and a homomorphism h: M → N with β∘h = f∘α. We say that h is a map *over f*, and *over A* if f = id. Put S_α = α^{-1}(A^×). The prelog ring is a *log ring* if α restricts to a bijection S_α → A^×.

*Lemma.* (A, M, α) is a log ring if and only if every m with α(m) ∈ A^× is a unit of M, and α: M^× → A^× is bijective.

*Proof.* Units of M map to units, so M^× ⊆ S_α. If the second condition holds, then M^× = S_α, and the first condition follows. Conversely let S_α → A^× be bijective and m ∈ S_α. Choose n ∈ S_α with α(n) = α(m)^{-1}. Then α(mn) = 1 = α(1), so mn = 1. Hence S_α = M^×. ∎

The lemma is used as the definition in Lean, because Tau Ceti's `DeltaLogStructure.monoidFrobenius` has the bijectivity of `Units.map α` as its hypothesis.

*We use the following property all the time:* in a log ring, two elements of N with the same image in B are equal if this image is a unit. We call it (U).

*Examples.*

1. The inclusion A^× → A is a log ring, the *trivial log structure*.
2. The trivial monoid {1} → A is a log ring only if A^× = {1}.
3. If A^× ≠ {1}, the map ℕ → A, n ↦ t^n, is not a log ring. If t is not a unit, then S_α = {0}, and the units other than 1 are missing. If t is a unit, then S_α = ℕ, and a bijective homomorphism ℕ → A^× does not exist, because ℕ is not a group. So charts are not log rings in cases of interest.

**1.2 ✔ (the associated log ring).** Let (A, M, α) be a prelog ring and S = S_α. On M × A^× let (m, u) ~ (m′, u′) if there are s, t ∈ S with

  ms = m′t and u·α(t) = u′·α(s).

*Proposition.*

(a) This is a congruence, that is an equivalence relation compatible with products. The quotient M^a, with M → M^a, m ↦ [m, 1], and A^× → M^a, u ↦ [1, u], is the pushout of M ← S → A^× in commutative monoids.

(b) α^a[m, u] = α(m)u is a well-defined homomorphism M^a → A, and (A, M^a, α^a) is a log ring.

(c) *(universal property)* Let (B, N, β) be a log ring and (f, h): (A, M) → (B, N) a map of prelog rings. There is exactly one homomorphism h^a: M^a → N over f with h^a[m, 1] = h(m).

(d) If (A, M) is a log ring, then M → M^a is an isomorphism.

(e) If M is integral, that is if xz = yz implies x = y, then so is M^a.

*Proof.* (a) Reflexivity and symmetry are clear. If ms = m′t, uα(t) = u′α(s) and m′s′ = m″t′, u′α(t′) = u″α(s′), then m·ss′ = m′ts′ = m″·tt′ and u·α(tt′) = u′α(s)α(t′) = u″·α(ss′). For products one multiplies the equations. For s ∈ S we have (ms, u) ~ (m, α(s)u), so the two maps from S to M^a agree. Conversely let ~′ be a congruence that contains all these pairs, and let (m, u) ~ (m′, u′) as above. Then (m, u) ~′ (ms, uα(s)^{-1}) = (m′t, u′α(t)^{-1}) ~′ (m′, u′). So ~ is the smallest such congruence, which is the pushout.

(b) From the two equations, α(m)u·α(s)α(t) = α(m′)u′·α(s)α(t), and α(s)α(t) is a unit. If α(m)u is a unit, then m ∈ S and [m, u] = [1, α(m)u]. So the elements of M^a with unit image are the [1, v] with v ∈ A^×, and α^a[1, v] = v. Hence they map bijectively to A^×.

(c) For u ∈ A^× let j(u) ∈ N be the element with β(j(u)) = f(u). It is unique by (U), so j is a homomorphism A^× → N. For s ∈ S the elements h(s) and j(α(s)) have the same image f(α(s)), a unit, so they are equal. By (a) there is a homomorphism h^a with h^a[m, u] = h(m)j(u), and β(h^a[m, u]) = f(α(m)u). For uniqueness, the value on [1, u] has image f(u), so it is j(u) by (U).

(d) By (c) the identity of M extends to M^a → M, and the composites are the identity, by uniqueness in (c) for M^a.

(e) Let [m, u][k, w] = [m′, u′][k, w], so mks = m′kt and uwα(t) = u′wα(s) for some s, t ∈ S. Cancel k and w. ∎

So (A, M) ↦ (A, M^a) is a functor to log rings, left adjoint to the inclusion. It is the identity on A.

**1.3 ✔ (example: charts by coordinates).** Let N be a set, t_j ∈ A for j ∈ N, and α: ℕ^N → A, e_j ↦ t_j, where ℕ^N is the free commutative monoid. Let N′ be the set of all j with t_j not a unit. Then (ℕ^N)^a ≅ ℕ^{N′} × A^×, with α^a(m, u) = t^m u. So coordinates that are units can be left out.

*Proof.* Let Q = ℕ^{N′} × A^×. If t^m u is a unit, then so is every t_j with m_j > 0. For m ∈ ℕ^{N′} this forces m = 0. So Q is a log ring. The map ℕ^N → Q sends e_j to (e_j, 1) for j ∈ N′ and to (0, t_j) otherwise. A homomorphism h over f from ℕ^N to a log ring extends to Q in exactly one way: on ℕ^{N′} it is h, on A^× it is j of 1.2(c), and it has the right value on the other e_j by (U). So Q has the universal property of 1.2(c). ∎

*Tests.* For t = 0 and N = {1} this gives ℕ × A^×, with α^a(n, u) = 0^n u, if A ≠ 0. So α^a need not be injective. For t a unit it gives A^×.

**1.4 ✔ (change of the ring).** Let f: A → B be a ring map and (A, M, α) a prelog ring. Write M_f for M with the map f∘α: M → B, and put f^•M = (M_f)^a. The map M → M^a induces an isomorphism f^•M → f^•(M^a). For g: B → C we have (gf)^•M ≅ g^•(f^•M).

*Proof.* Let (B, N) be a log ring. By 1.2(c) a map M_f → N over B is the same as a map M^a → N over f, that is a map (M^a)_f → N over B. So f^•M and f^•(M^a) represent the same functor on log rings with ring B. Applying this to g and the prelog ring (B, M_f) gives (gf)^•M = g^•(M_f) ≅ g^•((M_f)^a) = g^•(f^•M). ∎

**1.5 ✔ (δ_log-structures as lifts).** Let A be a δ-ring. A δ_log-structure on (A, M, α) is a map δ_log: M → A with δ_log(1) = 0 and

  α(m)^p·δ_log(m) = δ(α(m)), δ_log(mm′) = δ_log(m) + δ_log(m′) + p·δ_log(m)δ_log(m′).

Let R(A) = {(a, d) ∈ A × A : a^p d = δ(a)}, with the product (a, d)(a′, d′) = (aa′, d + d′ + pdd′).

*Proposition.*

(a) R(A) is a commutative monoid with unit (1, 0), and ρ: R(A) → A, (a, d) ↦ a, is a homomorphism. The second coordinate is a δ_log-structure on (A, R(A), ρ).

(b) δ_log-structures on (A, M, α) correspond bijectively to homomorphisms g: M → R(A) with ρ∘g = α, by g(m) = (α(m), δ_log(m)).

(c) (A, R(A), ρ) is a log ring.

(d) A map f: A → B of δ-rings induces a homomorphism R(f): R(A) → R(B) over f. A map (f, h) of prelog rings with δ_log-structures g and g′ is compatible with δ_log if and only if g′∘h = R(f)∘g.

*Proof.* (a) The product rule for δ is δ(aa′) = a^pδ(a′) + a′^pδ(a) + pδ(a)δ(a′) = (aa′)^p(d′ + d + pdd′). So the product stays in R(A). The operation d ∗ d′ = d + d′ + pdd′ is associative and commutative with unit 0, and δ(1) = 0. The last statement and (b) hold by definition.

(c) If a is a unit, then d = δ(a)a^{-p} is the only d with (a, d) ∈ R(A). So ρ^{-1}(A^×) → A^× is bijective.

(d) a^p d = δ(a) implies f(a)^p f(d) = δ(f(a)). The rest compares second coordinates. ∎

(b) is a variant of Tau Ceti's `DeltaLogStructure.equivWittLog` with the elements (1, d) of W₂(A).

**1.6 ✔ (δ_log on the associated log ring; [K1, 2.14], [IV, §8.5(1)]).** Let (A, M, α) be a prelog ring over a δ-ring with a δ_log-structure.

(a) There is exactly one δ_log-structure on (A, M^a) for which M → M^a is compatible with δ_log. It is

  δ_log[m, u] = δ_log(m) ∗ δ(u)u^{-p}, where d ∗ d′ = d + d′ + pdd′.

(b) Let (B, N) be a log ring over a δ-ring with a δ_log-structure, and (f, h): (A, M) → (B, N) a map compatible with δ and δ_log. Then the map h^a of 1.2(c) is compatible with δ_log.

*Proof.* (a) By 1.5(b) the given structure is a homomorphism g: M → R(A) over A. As R(A) is a log ring, 1.2(c) gives exactly one homomorphism g^a: M^a → R(A) over A that extends g. By 1.5(b) this is the claim. The formula follows from [m, u] = [m, 1][1, u] and 1.5(c).

(b) Let g^a and g′: N → R(B) be the homomorphisms of the two structures. Then g′∘h^a and R(f)∘g^a are homomorphisms M^a → R(B) over f, which agree on M by 1.5(d). As R(B) is a log ring, they are equal by 1.2(c). ∎

*Remarks.*

1. The proof works for every number p ≥ 1 and needs no completeness. In [K1] all rings are ℤ_(p)-algebras. In Lean the structure on M^a is Tau Ceti's `DeltaLogStructure.logification`, which is stated for a prime p. The formula and (b) are proved here.
2. If p lies in the Jacobson radical of A, the elements 1 + pδ_log(m) are units, and M^a has the Frobenius φ[m, u] = [m^p, (1 + pδ_log(m))·φ(u)]. It is Tau Ceti's `monoidFrobenius` for the log ring M^a, because u^p(1 + pδ_log(u)) = φ(u).

**1.7 ✔ (adding units).** Let (A, M, α) be a prelog ring and V ⊆ A^× a subgroup. Let M·V be the monoid M × V with (m, v) ↦ α(m)v. Then M → M·V, m ↦ (m, 1), induces an isomorphism M^a → (M·V)^a. If A is a δ-ring, every δ_log-structure on M extends to exactly one on M·V.

*Proof.* Let (A, N) be a log ring. A homomorphism M·V → N over A is a pair of homomorphisms M → N and V → N over A, and there is exactly one of the second kind, by (U). So M^a and (M·V)^a have the same universal property. The second statement is the same argument for N = R(A), by 1.5. ∎

This is used for M = ℕ^N and V = 1 + I, where (A, I) is a prism. So ℕ^N × (1 + I) and the chart ℕ^N have the same associated log ring.

## 2. Prelog prisms

**2.1 ✔ (the category).** A *prelog prism* X = (A, I, M) is a prism (A, I) with a prelog ring (A, M, α) and a δ_log-structure on it (`PrelogPrism` in Tau Ceti). A map (A, I, M) → (B, J, N) is a map (f, h) of prelog rings compatible with δ and δ_log and with f(I) ⊆ J. Let 𝒫 be the category of prelog prisms, 𝒫^log the full subcategory of those for which (A, M) is a log ring, and Prism the category of prisms.

(a) The functor from 𝒫 to pairs of a ring and a monoid is faithful. (f, h) is an isomorphism if and only if f and h are bijective.

(b) *(logification)* X^a = (A, I, M^a) defines a functor 𝒫 → 𝒫^log, left adjoint to the inclusion. The underlying prism does not change.

*Proof.* (a) The first statement is the definition of equality of maps. Let f and h be bijective. Then f^{-1} and h^{-1} are compatible with α, δ and δ_log. By rigidity [BS, 3.5] J = f(I)B, which is f(I) because f is surjective. So f^{-1}(J) = I. The converse is clear.

(b) This is 1.2(c) with 1.6. ∎

An object of 𝒫^log is not yet a log prism in the sense of [K1, 3.3]. A log prism has a sheaf of monoids on Spf A, see section 8. In general the global sections of this sheaf are more than M^a.

**2.2 ✔ (trivial log structures).** Let ω: 𝒫 → Prism be the functor (A, I, M) ↦ (A, I).

(a) ω has a left adjoint (A, I) ↦ (A, I, {1}) and a right adjoint (A, I) ↦ (A, I, R(A)). Both are fully faithful.

(b) The logification of (A, I, {1}) is triv(A, I) = (A, I, A^×). The functor triv: Prism → 𝒫^log is fully faithful, and left adjoint to ω restricted to 𝒫^log.

*Proof.* (a) A map (A, I, {1}) → (B, J, N) is a map of prisms, as the condition on monoids is empty: 1 ↦ 1 and δ_log(1) = 0. Now consider maps (A, I, M) → (B, J, R(B)) over a given map f of prisms. By 1.5(d) such an h satisfies g′∘h = R(f)∘g, where g′ is the homomorphism that belongs to the structure on R(B). This is the identity of R(B). So h = R(f)∘g is the only possibility, and it is one. In both cases ω applied to the adjoint is the identity, and the unit, or counit, is the identity. So the adjoints are fully faithful.

(b) Here S = {1} and M^a = A^×. The δ_log-structure is the only one, by 1.6(a). For (B, J, N) in 𝒫^log, 2.1(b) and (a) give Hom(triv(A, I), (B, J, N)) = Hom((A, I, {1}), (B, J, N)) = Hom((A, I), (B, J)). The adjoint is fully faithful since ω∘triv = id. ∎

So the prisms are a full subcategory of the prelog prisms, and maps from a trivial log structure see only the prism. This is the statement that the theory with trivial log structures is the theory without them, on the level of objects and maps. For the sites it is stated in stages 5 and 7.

*Remark.* As ω has a right adjoint, it preserves colimits. So a coproduct in 𝒫 has the coproduct of the prisms as its prism. This is not the coproduct of log prisms over a chart: there the ratios of the coordinates are adjoined as units, which changes the ring. The difference is the condition M/(1 + I) ≅ P of stage 4, that the log structure of A/I is the given one. It cuts out a full subcategory of the prelog prisms over (R, P), and ω restricted to it need not preserve coproducts.

**2.3 ✔ (pushforward along a map of prisms).** Let X = (A, I, M) be a prelog prism and f: (A, I) → (B, J) a map of prisms. Then f_!X = (B, J, M_f), with δ_log = f∘δ_log, is a prelog prism, and (f, id): X → f_!X is a map. For every map g: (B, J) → (C, K) of prisms and every Y = (C, K, L) in 𝒫, composition with (f, id) is a bijection from the maps f_!X → Y over g to the maps X → Y over gf.

*Proof.* The three rules for δ_log are preserved by f, since f commutes with δ. This is Tau Ceti's `DeltaLogStructure.map`. On both sides a map is a homomorphism h: M → L such that γ∘h = g∘f∘α, where γ: L → C belongs to Y, and δ_log∘h = g∘f∘δ_log. ∎

**2.4 ✔ (strict maps).** Let (f, h): (A, I, M) → (B, J, N) be a map of prelog prisms. It is *strict* if the induced map f^•M → N^a of log rings over B is an isomorphism. This depends only on the prelog rings.

(a) X → X^a and X → f_!X are strict. Isomorphisms are strict. In 𝒫^log, a map over the identity of A is strict if and only if it is an isomorphism.

(b) Let F: X → Y be strict and G: Y → Z a map. Then GF is strict if and only if G is.

(c) (f, h) is strict if and only if its logification X^a → Y^a is.

(d) A map between trivial log structures is strict. The map (A, I, {1}) → (A, I, M) is strict if and only if α(M) ⊆ A^×.

*Proof.* (a) For X → X^a this is 1.2(d) for the log ring M^a, and for X → f_!X both sides are (M_f)^a. The rest is 1.2(d).

(b) Let X, Y, Z have the rings A, B, C and the monoids M, N, L, and let f, g be the ring maps. By 1.4 the map (gf)^•M → L^a is the composite (gf)^•M ≅ g^•(f^•M) → g^•(N^a) ≅ g^•N → L^a. The middle map is an isomorphism because F is strict. So the composite is an isomorphism if and only if g^•N → L^a is.

(c) Apply (b) to the two composites in the square with X → X^a and Y → Y^a. Since X → X^a is strict, X → Y^a is strict if and only if X^a → Y^a is. Since Y^a is a log ring, X → Y^a is strict if and only if X → Y is, by the definition.

(d) For the first statement, f^•(A^×) = B^×, by 1.4 and 1.2 for {1}. For the second, {1}^a = A^×, and A^× → M^a is an isomorphism if and only if all of M^a has unit images, that is if α(M) ⊆ A^×: if so, M^a = A^× by 1.2(b), and the converse is clear. ∎

*Test.* Let t ∈ A not be a unit. The map (A, I, ℕ) → (A, I, ℕ), n ↦ 2n, where 1 ∈ ℕ maps to t² on the left and to t on the right and δ(t) = δ_log = 0 (for example t = u in W(k)⟦u⟧), is not strict: by 1.3 it is ℕ × A^× → ℕ × A^×, (n, u) ↦ (2n, u).

**2.5 ✔ (flat maps; [K1, after 3.4], [IV, §8.8]).** Let (A, I) be a bounded prism, that is, the p-power torsion of A/I is killed by a power of p. Let B be a δ-ring over A that is derived (p, I)-complete and (p, I)-completely flat over A.

(a) B has no I-torsion: if b ∈ B and Ib = 0, then b = 0.

(b) (B, IB) is a prism. For every prelog prism X = (A, I, M), (B, IB, M_f) is a prelog prism, X → (B, IB, M_f) is strict, and it has the universal property of 2.3.

*Proof.* (a) This holds for every A-module M in place of B that is derived p-complete and (p, I)-completely flat, and for every invertible ideal I of a ring A such that a power p^c kills the p-power torsion of A/I. We write M for B.

*Two injective maps.* Let f: X → Y be an injective map of A-modules whose cokernel is killed by a power of (p, I). Then f ⊗ M is injective, because Tor_1^A(M, coker f) = 0. (In Tau Ceti: `IsCompletelyFlatModule.isZero_Tor_of_primaryComponent_eq_top`.) Let J = {a ∈ A : p^c a ∈ I}. Then I ⊆ J, and pa ∈ J implies p^{c+1}a ∈ I, so a ∈ J. The module J/I is killed by I and p^c, and A/(J + pA) by I and p. So I ⊗ M → J ⊗ M and (J + pA) ⊗ M → M are injective.

*T′ = pT′ for T′ = ker(J ⊗ M → M).* The sequence 0 → J → J ⊕ A → J + pA → 0 with a ↦ (−pa, a) and (j, a) ↦ j + pa is exact, by the property of J. Let y ∈ T′. Its image in (J + pA) ⊗ M is zero, because (J + pA) ⊗ M → M is injective. Since ⊗ M is right exact, there is z ∈ J ⊗ M that maps to (y, 0) in (J ⊕ A) ⊗ M. So y = −pz, and z ↦ 0 in M, that is z ∈ T′.

*T = pT for T = ker(I ⊗ M → M).* Let x ∈ T. Its image in J ⊗ M is in T′, so it is p^{c+1}z with z ∈ T′. Let w be the image of z under p^c: J → I. Then w ∈ T, and x and pw have the same image in J ⊗ M. So x = pw.

*Conclusion.* Let φ: I → A be a homomorphism. The map φ ⊗ M: I ⊗ M → M sends T to a submodule N of M with N = pN. Since M is derived p-complete, N = 0. (In Tau Ceti: `IsDerivedComplete.apply_eq_zero_of_le_pointwise_smul`.) Now let m ∈ M with Im = 0. For a ∈ I the element a ⊗ m is in T, so φ(a)m = 0. As I is invertible, 1 is a sum of elements φ(a). So m = 0.

(b) By (a) and [BS, 3.5] (`Prism.baseChange` in Tau Ceti) (B, IB) is a prism. The rest is 2.3 and 2.4(a). ∎

*Remarks.*

1. Only flatness is used, not faithful flatness. The argument needs Tor_1 only for the two injective maps, and no completeness of I ⊗ M.
2. The δ_log-structure on (B, M_f) is no choice: it is f∘δ_log, because X → (B, IB, M_f) has to be compatible with δ_log.
3. If (A, I) is not bounded, (a) is an assumption on B, as in Tau Ceti's `PrelogPrism.exists_ideal_eq_map_iff`.
4. *Covers.* In stage 5 the covers are the strict maps whose map of prisms is (p, I)-completely faithfully flat. That strict maps compose is 2.4(b). That completely faithfully flat maps compose and are stable under base change has nothing to do with log structures and is 5.3.

## 3. Tests for stages 1 and 2

Each definition gets an example in Lean that would fail if it were wrong.

1. *Log rings (1.1).* A^× → A is a log ring. For A = ℤ_p, the maps {1} → A and ℕ × A^× → A, (n, u) ↦ u, are not. In the first one units are missing, in the second one S_α → A^× is not injective.
2. *Associated log ring (1.2).* For ℕ → ℤ_p with 1 ↦ p it is ℕ × ℤ_p^×, for 1 ↦ 1 + p it is ℤ_p^×.
3. *δ_log (1.6).* On ℤ_p with φ = id, δ_log(1 + p) = (1 − (1 + p)^{p−1})/(p(1 + p)^{p−1}) ≠ 0 in the trivial log structure. For the zero chart ℕ → ℤ_p, 1 ↦ 0, with δ_log = 0, δ_log[n, u] = δ_log(u).
4. *Trivial log structures (2.2).* There is no map from the zero chart (ℤ_p, (p), ℕ), 1 ↦ 0, to (ℤ_p, (p), ℤ_p^×), although the prisms are equal. So ω is not full. The chart 1 ↦ p cannot be used here: it has no δ_log, because p^p does not divide δ(p) = 1 − p^{p−1}.
5. *Strict maps (2.4).* The map n ↦ 2n above.

## 4. The Lean files for stages 1 and 2

Names and folders follow Tau Ceti, so that a file can be moved without changes to its content. The namespace is `TauCeti`. The paths below are relative to `LogPrismatic/LogPrismatic/`. All files are in the state "proved, not offered".

| File | Content | Roadmap of Tau Ceti |
|---|---|---|
| `Log/LogRing.lean` | 1.1 | CrystallineCohomology, CR.5:log-algebra.1 |
| `Log/Logification.lean` | 1.2, 1.4, 1.7 for rings; the construction of M^a and the first part of (a) are Tau Ceti's (`MonoidHom.Logification`) | the same |
| `Log/Chart.lean` | 1.3 | the same |
| `Log/Strict.lean` | 2.4 for prelog rings | used in BreuilKisinModules, Layer 4 |
| `DeltaRing/Log/Lift.lean` | 1.5 | [IV], §8.3 (the right adjoint to prelog rings) |
| `DeltaRing/Log/Logification.lean` | 1.6, 1.7 for δ_log | [IV], §8.5(1) |
| `Prismatic/Log/Category.lean` | 2.1, 2.2 | [IV], §8.8 |
| `Prismatic/Log/Strict.lean` | 2.3, 2.4 | used in BreuilKisinModules, Layer 4 |
| `Prismatic/NoTorsion.lean` | 2.5 (a), without log structures | [IV], §8.8; [BS, 3.7] |
| `Prismatic/Log/Flat.lean` | 2.5 (b) | [IV], §8.8 |
| `Examples/{LogRing,PrelogPrism}.lean` | section 3 | |

| Statement | Lean |
|---|---|
| 1.1 | `IsLogRing`, `isLogRing_iff_existsUnique`, `isLogRing_units`, (U): `IsLogRing.eq_of_apply_eq` |
| 1.2 | `Logification`; (a) `Logification.of_mul_unit_eq_iff`, `Logification.desc`, `Logification.hom_ext`; (b) `Logification.isLogRing_toRing`; (c) `Logification.lift`, `Logification.eq_lift`; (d) `Logification.bijective_of`; (e) `Logification.isCancelMul` |
| 1.3 | `coordChart`, `Logification.coordEquiv`, `Logification.coordLogRing_coordEquiv` |
| 1.4 | `Logification.bijective_map_of` |
| 1.5 | `LogPair`; (a) `LogPair.deltaLogStructure`; (b) `DeltaLogStructure.equivLift`; (c) `LogPair.isLogRing_proj`; (d) `LogPair.map`, `DeltaLogStructure.toLogPair_comp_iff` |
| 1.6 | (a) `DeltaLogStructure.existsUnique_logification`, `DeltaLogStructure.deltaLog_logification`; (b) `DeltaLogStructure.Hom.liftLogification` |
| 1.7 | `Logification.bijective_map_inl`, `DeltaLogStructure.coprodUnits`, `DeltaLogStructure.coprodUnits_unique` |
| 2.1 | `PrelogPrismCat`; (a) `PrelogPrismCat.hom_ext`, `PrelogPrismCat.isIso_iff_bijective`; (b) `PrelogPrismCat.logification`, `PrelogPrismCat.logificationAdjunction` |
| 2.2 | (a) `PrelogPrismCat.freeAdjunction`, `PrelogPrismCat.cofreeAdjunction`, `PrelogPrismCat.freeFullyFaithful`, `PrelogPrismCat.cofreeFullyFaithful`; (b) `PrelogPrismCat.triv`, `PrelogPrismCat.trivAdjunction`, `PrelogPrismCat.trivFullyFaithful`, `PrelogPrismCat.freeCompLogification` |
| 2.3 | `PrelogPrism.pushforward`, `PrelogPrism.pushforwardEquiv` |
| 2.4 | `IsStrict`, `PrelogPrism.Hom.IsStrict`; (a) `PrelogPrism.Hom.isStrict_toLogify`, `PrelogPrism.Hom.isStrict_toPushforward`, `PrelogPrismCat.strict_of_isIso`, `PrelogPrismCat.strict_iff_isIso`; (b) `PrelogPrism.Hom.IsStrict.comp_iff`; (c) `PrelogPrismCat.strict_logification_iff`; (d) `PrelogPrismCat.strict_triv`, `PrelogPrism.Hom.isStrict_iff_forall_isUnit` |
| 2.5 | (a) `eq_zero_of_isCompletelyFlatModule`, `Prism.IsBounded.eq_zero_of_isCompletelyFlatModule`; (b) `Prism.flatBaseChange`, `PrelogPrism.flatBaseChange`, `PrelogPrism.isStrict_toFlatBaseChange`, `PrelogPrism.isFlat_toFlatBaseChange`, `PrelogPrism.flatBaseChange_eq_pushforward` |

Not formalized: the remarks, the functoriality of 1.2 as a functor on a category of prelog rings (for prelog prisms it is 2.1(b)), and the literal statement in 1.2(a) that M^a is a pushout in Mathlib's category of monoids. Its universal property is `Logification.desc` with `Logification.hom_ext`.

Differences between Lean and the text: in the category `PrelogPrismCat` the ring and the monoid are in the same universe. In 1.7 the subgroup V ⊆ A^× is any monoid with a homomorphism to A^×. In 2.4(a) the map on rings may be any bijection.

1.1–1.4 are about rings and monoids only and could also be of interest to Mathlib.

## 5. The prismatic site and its crystals

This is stage 3. There are no log structures here. The statements are made so that stages 5 and 7 can use them for log prisms: crystals are defined for any category with a functor to bounded prisms, and 5.7 and 5.10 list what such a category must satisfy. All statements are proved in Lean; the names, and the few remarks that are left out, are in 5.14.

More references:

- [FC] B. Bhatt, P. Scholze, *Prismatic F-crystals and crystalline Galois representations*, arXiv:2106.14735.
- [BMS2] B. Bhatt, M. Morrow, P. Scholze, *Topological Hochschild homology and integral p-adic Hodge theory*, arXiv:1802.03261.
- [Y1] A. Yekutieli, *Flatness and completion revisited*, arXiv:1606.01832.
- [Y2] A. Yekutieli, *Weak proregularity, derived completion, adic flatness, and prisms*, arXiv:2002.04901.
- [I], [III] The roadmaps PrismaticCohomology and PrismaticCohomologyPartIII of Tau Ceti.

**Conventions.** For a prism (A, I) put J_A = (p) + I. The ideal I is invertible, so it is finitely generated and flat, and an element of A that is killed by I is 0. For an A-module M write M_n = M/J_AⁿM and A_n = A/J_Aⁿ, n ≥ 1. M is *complete* if M → lim M_n is bijective. A map (A, I) → (B, J) of prisms satisfies J = IB [BS, 3.5], so J_B = J_A B. Hence B_n = B/J_AⁿB, and there is no difference between completeness over A and over B. A prism is *bounded* if a power of p kills the p-power torsion of A/I. We use from Tau Ceti:

- (B1) A bounded prism is complete, A/I is p-adically complete, and for every n some power p^{c_n} kills the p-power torsion of A/Iⁿ (`Prism.IsBounded.isAdicComplete`, `.isAdicComplete_quotient_ideal_pow`, `.exists_forall_pow_mul_mem_pow`).
- (B2) M is called *completely flat* over (A, I) if Tor_i^A(M, A/J_A) = 0 for i > 0 and M_1 is flat over A_1, and *completely faithfully flat* if moreover M_1 is faithfully flat over A_1. If M is completely flat, then Tor_i^A(M, N) = 0 for all i > 0 and all N killed by a power of J_A. For flatness it is enough to know this for the N killed by J_A (`isCompletelyFlatModule_iff_forall_isTorsionBySet`, `IsCompletelyFlatModule.isZero_Tor_of_primaryComponent_eq_top`).

All arrows go in the direction of the rings. So the site is the opposite of the categories below, and a fibre product of the site is a pushout here.

### Complete flatness modulo powers

**5.1 ✔ (complete flatness is flatness modulo all J_Aⁿ; [BMS2, 4.7], [Y1, 5.9]).** Let (A, I) be a bounded prism.

(a) If M is completely flat over A, then M_n is flat over A_n for all n. If M is completely faithfully flat, then M_n is faithfully flat over A_n.

(b) Let M be complete, and let M_n be flat over A_n for all n. Then M is completely flat.

*Proof.* (a) For an A_n-module N, B2 gives Tor_1^A(M, N) = 0. So N ↦ M ⊗_A N = M_n ⊗_{A_n} N is exact on A_n-modules. (In Tau Ceti: `ModuleCat.flat_baseChange_of_forall_isZero_Tor_one`.) Let M_1 be faithfully flat and M_n ⊗ N = 0. Then M_1 ⊗ (N/J_A N) = 0, so N = J_A N, and N = 0 because J_A is nilpotent on N.

(b) In steps 1 to 3 let N be a module killed by J_A. We need Tor_i(M, N) = 0 for i > 0, for the Tor over A.

*Step 1 (a criterion).* Let Q be an A-module whose identity is a finite sum Σ b_k ψ_k with b_k ∈ J_A and ψ_k ∈ End_A(Q). Then Tor_i(Q, N) = 0 for all i. Indeed Tor_i(–, N) is additive and A-linear, so the identity of Tor_i(Q, N) is Σ b_k Tor_i(ψ_k, N). This is 0, because b_k kills N.

*Step 2 (completed free modules).* Let X be a set, F = A^(X) the free module and F̂ = lim F_n. As A is complete, F̂ is the module of the families x ∈ A^X such that for every n almost all x_j lie in J_Aⁿ. Let F′ ⊆ F̂ be the submodule of the families such that for every n almost all x_j lie in Iⁿ. So F ⊆ F′ ⊆ F̂. We claim that Tor_i(F̂, N) = 0 for i > 0. As F is free, it is enough that Q = F′/F and Q = F̂/F′ satisfy the condition of step 1.

*Q = F̂/F′: multiplication by p is bijective on Q.* Then id = p·p^{−1}. For surjectivity let x ∈ F̂. Since J_A^{2n} ⊆ pⁿA + Iⁿ, and ⋂ J_Aⁿ = 0, we can write x_j = p^{n(j)}a_j + y_j with y_j ∈ I^{n(j)}, such that for every n almost all j have n(j) ≥ n or x_j = a_j = y_j = 0. We may take n(j) ≥ 1 after changing finitely many coordinates, which changes x by an element of F. Then (y_j) ∈ F′, and x ≡ p·(p^{n(j)−1}a_j) with (p^{n(j)−1}a_j) ∈ F̂. For injectivity let x ∈ F̂ with px ∈ F′, and fix n. Let m = max(n, c_n). For almost all j we have px_j ∈ Iⁿ and x_j = p^m a + y with y ∈ I^m ⊆ Iⁿ. So p^{m+1}a ∈ Iⁿ, hence p^{c_n}a ∈ Iⁿ, and x_j ∈ Iⁿ. So x ∈ F′.

*Q = F′/F: we have IQ = Q, and if q ∈ Q and Iq = 0, then q = 0.* Let I = (a_1, …, a_r), and let x ∈ F′. After changing finitely many coordinates, x_j ∈ I^{n(j)} with n(j) ≥ 1, where for every n almost all j have n(j) ≥ n or x_j = 0. Write x_j = Σ a_i y_{ij} with y_{ij} ∈ I^{n(j)−1}, and y_{ij} = 0 if x_j = 0. Then (y_{ij})_j ∈ F′. This shows IQ = Q. If Ix ⊆ F, then a_i x_j = 0 for all i and almost all j. So Ix_j = 0 and x_j = 0 for these j, that is x ∈ F.

Now let φ: I → A be a homomorphism. Define ψ_φ: Q → Q by ψ_φ(Σ a_i q_i) = Σ φ(a_i)q_i. This is well defined: r = Σ φ(a_i)q_i satisfies br = Σ φ(b)a_i q_i = φ(b)·Σ a_i q_i for all b ∈ I, and this determines r. As I is finitely generated projective, there are b_k ∈ I and φ_k: I → A with a = Σ φ_k(a)b_k for a ∈ I. So Σ b_k ψ_{φ_k} = id.

*Step 3 (all M).* Let 𝒜 be the class of modules M as in (b). For M in 𝒜 choose a free module F with a surjection F → M, and let M′_n be the kernel of F_n → M_n. As M_n is flat, M′_n is flat over A_n, the reduction of M′_{n+1} modulo J_Aⁿ is M′_n, and M′_n ⊗_{A_n} N′ → F_n ⊗_{A_n} N′ is injective for all A_n-modules N′. The maps M′_{n+1} → M′_n are surjective, so the limit is an exact sequence 0 → M′ → F̂ → M → 0 with M′ = lim M′_n. As J_A is finitely generated, M′/J_AⁿM′ = M′_n (Stacks, Tag 09B8). So M′ is in 𝒜. The long exact sequence and step 2 give Tor_{i+1}(M, N) ≅ Tor_i(M′, N) for i ≥ 1, and Tor_1(M, N) is the kernel of M′ ⊗ N → F̂ ⊗ N, which is the injective map M′_1 ⊗ N → F_1 ⊗ N. So Tor_1(M, N) = 0 for all M in 𝒜, and by induction Tor_i(M, N) = 0 for all i ≥ 1. ∎

*Remarks.*

1. [BMS2, 4.7(2)] is the corresponding statement for the ideal (p) in a ring with bounded p-power torsion. It assumes in addition that the p-power torsion of M is bounded. The proof above does not need this. The proof there uses pro-systems in the derived category. The one above uses only the long exact sequence.
2. *Where it is known.* The first statement of (a) is Stacks, Tag 051C, which holds for any ideal of any ring and assumes only that M_1 is flat and Tor_1(M, A/J_A) = 0. For (b) there is no exact match in the Stacks project. Tag 0912 is the closest: it assumes that A is Noetherian and concludes that M is flat. The general form of (b) is [Y1, 5.9], for weakly proregular ideals, and J_A is weakly proregular if (A, I) is bounded [Y2, 7.3]. Step 3 is close to the proof there. Step 2 replaces weak proregularity by a direct computation.
3. *What is expected to replace it.* (b) is planned for Tau Ceti in the general form, in the roadmap DerivedModuleAlgebra, §1.11. Then only the weak proregularity of J_A remains to be shown. The rest of this section uses the statement of 5.1 and nothing from its proof.
4. Boundedness of A is needed only in step 2, to show that p is injective on F̂/F′.
5. So for bounded prisms, a map (A, I) → (B, IB) is flat, or faithfully flat, if and only if all A_n → B_n are.

**5.2 ✔ (boundedness passes to flat modules).** Let (A, I) be a prism such that p^c kills the p-power torsion of A/I, and let M be completely flat. Then p^c kills the p-power torsion of M/IM.

*Proof.* Let Ā = A/I, let T ⊆ Ā be the p-power torsion and Ā′ = Ā/T. Multiplication by p on Ā′ is injective, and its cokernel is killed by J_A. So Tor_1(M, Ā′/p) = 0, and p is injective on M ⊗ Ā′. This is the quotient of M/IM by the image of T ⊗ M. So an element of M/IM killed by a power of p lies in this image, which is killed by p^c. ∎

Together with 2.5(b): if (A, I) is bounded and B is a δ-ring over A that is derived complete and completely flat, then (B, IB) is a bounded prism. In particular B is complete.

**5.3 ✔ (composition and pushouts; [BS, 3.12]).** Let Prism^b be the category of bounded prisms. A *cover* is a map in it that is completely faithfully flat.

(a) Isomorphisms are covers. Flat maps and covers are stable under composition.

(b) Let (A, I) → (B, IB) be flat and (A, I) → (C, IC) any map in Prism^b. Let D be the completion of B ⊗_A C for J_A. Then (D, ID) is a bounded prism, and it is the pushout in Prism^b. The map C → D is flat, and it is a cover if A → B is one. Moreover D_n = B_n ⊗_{A_n} C_n.

*Proof.* (a) By 5.1 this is the same statement for the rings A_n, as the rings are complete by B1.

(b) Let E = B ⊗_A C. By Tau Ceti E has exactly one δ-structure for which B → E and C → E are δ-maps (`DeltaRing.tensorProduct`), and D has one for which E → D is a δ-map (`DeltaRing.adicCompletion`). As J_A is finitely generated, D is complete and D_n = E_n = B_n ⊗_{A_n} C_n. This is flat over C_n, and faithfully flat if B_n is so over A_n. By 5.1(b) D is completely flat over C, and then (D, ID) is a bounded prism by 2.5(b) and 5.2.

Let B → T and C → T be maps in Prism^b that agree on A. They give a δ-map E → T, with J_A T = J_T. As T is complete, it extends to exactly one map of rings D → T. This is a δ-map (`DeltaRing.isDeltaMap_of_comp_algebraMap_adicCompletion`), and it maps ID into IT. ∎

The construction with the underived completion of B ⊗_A C is correct although Tor_i^A(B, C) need not vanish: these groups disappear in the derived completion, which is the content of 5.1(b).

**5.4 ✔ (finite products).** Let (A, I) and (B, K) be bounded prisms. Then (A × B, I × K) is a bounded prism, and it is the product in Prism^b. The zero ring with the zero ideal is a bounded prism and the final object. The projections A × B → A are flat.

*Proof.* The δ-structure is given by components (`DeltaRing` on `A × B`), and so are the axioms: a module over A × B is a pair of modules, and invertibility, derived completeness, p ∈ I + φ(I)A and the bound on the torsion are checked on both. The projection is flat because A is a direct factor of A × B. ∎

### The site

**5.5 ✔ (prisms over R and the topology; [BS, 3.12, 4.1], [I, §§1.1, 1.2]).** Let R be a ring. 𝒫(R) is the category of bounded prisms (A, I) with a ring map R → A/I. Maps are maps of prisms that are compatible with the maps from R. The *absolute prismatic site* of R is its opposite. For a bounded prism (A, I) and an A/I-algebra R, the *relative* category 𝒫(R/A) has as objects the bounded prisms (B, IB) over (A, I) with a map R → B/IB of A/I-algebras.

A family X → Y_i, i = 1, …, m, m ≥ 0, is *covering* if the map X → ∏ Y_i is a cover. The *flat topology* is given by the sieves that contain a covering family.

(a) 𝒫(R) and 𝒫(R/A) have finite products and pushouts along flat maps, and the functor to Prism^b preserves them.

(b) This is a Grothendieck topology. A presheaf G (a covariant functor on 𝒫(R)) is a sheaf if and only if G(∏ Y_i) = ∏ G(Y_i) for all finite families, including G(0) = {∗}, and G(X) → G(Y) ⇉ G(Y ⊔_X Y) is an equalizer for every cover X → Y.

(c) Let J_X = (p) + I_X. For every n the functor X ↦ A_X/J_Xⁿ is a sheaf, and so are 𝒪: X ↦ A_X and 𝒪̄: X ↦ A_X/I_X.

*In Lean* a covering family is any family of flat maps that contains a finite covering family. This gives the same topology.

*Proof.* (a) A map from R to the quotient of a product is a pair of maps. In 5.3(b) the maps R → B/IB → D/ID and R → C/IC → D/ID agree if they come from the same map R → A/I. For 𝒫(R/A) the argument is the same.

(b) *Topology.* The identity is a covering family. Let X → Y_i be a covering family and Y_i → Z_{ij} one for every i. Then ∏_i Y_i → ∏_i ∏_j Z_{ij} is a product of covers, so a cover, because a module over a product is faithfully flat if and only if its components are. By 5.3(a) the family X → Z_{ij} is covering. Let X → Y_i be covering and X → X′ any map. All X → Y_i are flat, so the pushouts Y′_i = Y_i ⊔_X X′ exist. They are flat over X′, so their product is. Modulo J_X it is (∏ Y_{i,1}) ⊗ X′_1 by 5.3(b), which is faithfully flat over X′_1. So X′ → ∏ Y′_i is a cover.

*Sheaves.* Let G satisfy the two conditions, let X → Y_i be covering and s_i ∈ G(Y_i) a compatible family. Let s ∈ G(Y) correspond to (s_i), with Y = ∏ Y_i. By 5.3(b) Y ⊔_X Y = ∏_{i,j} Y_i ⊔_X Y_j, so the two images of s are equal, because their components are. So s comes from exactly one element of G(X), and it induces the s_i. For the converse let G be a sheaf. The empty family covers 0, so G(0) = {∗}. The projections Y → Y_i of a product form a covering family. Every family (s_i) is compatible: let a: Y_i → T and b: Y_j → T agree on Y. If i ≠ j, then the idempotent of Y_i in Y maps to 1 and to 0 in T, so T = 0. If i = j, then a = b, because Y → Y_i is surjective. So G(Y) = ∏ G(Y_i). The last condition is the sheaf condition for one cover.

(c) The first condition holds in all cases. Let X → Y be a cover and Z = Y ⊔_X Y. Then X_n → Y_n is faithfully flat and Z_n = Y_n ⊗_{X_n} Y_n, so X_n → Y_n ⇉ Z_n is an equalizer. The limit over n gives the statement for 𝒪. For 𝒪̄ the ring A_X/I_X is the limit of the A_X/((pⁿ) + I_X) by B1. As (pⁿ) + I_X contains J_Xⁿ, the same equalizers hold for these quotients. ∎

*Remarks.*

1. The families are finite and not single maps, as in [I, §1.1]. A single projection A × B → A is not a cover, but the two projections are a covering family. For crystals this makes no difference, see 5.7(c).
2. The vanishing of the higher cohomology of 𝒪 on objects [BS, 3.12] is not needed for crystals. It is 10.4.
3. The categories are not small. No sheafification is used, so this has no consequences here.

### Crystals

**5.6 ✔ (crystals for any category; [III, §7.1]).** Let 𝒞 be a category and 𝒪: 𝒞 → (rings) a functor. A *crystal of 𝒪-modules* 𝓕 consists of an 𝒪(X)-module 𝓕(X) for every X and, for every f: X → Y, an 𝒪(f)-semilinear map 𝓕(f): 𝓕(X) → 𝓕(Y), functorial in f, such that

  𝒪(Y) ⊗_{𝒪(X)} 𝓕(X) → 𝓕(Y), b ⊗ m ↦ b·𝓕(f)(m),

is an isomorphism. A morphism is a family of linear maps that commute with the 𝓕(f). It is a *vector bundle* if all 𝓕(X) are finite projective. The categories are Crys(𝒞, 𝒪) and Vect(𝒞, 𝒪). For X ↦ A_X on 𝒫(R) the second is lim Vect(A), the category of prismatic crystals in vector bundles of [FC, 2.7].

- *Unit:* 𝒪 is a vector bundle.
- *Restriction:* a functor G: 𝒟 → 𝒞 gives Crys(𝒞, 𝒪) → Crys(𝒟, 𝒪∘G). For R → R′ this is the pullback from 𝒫(R) to 𝒫(R′).
- *Change of coefficients:* a natural map 𝒪 → 𝒪′ gives 𝓕 ↦ 𝒪′ ⊗_𝒪 𝓕.
- *Internal Hom* (a remark, not used below)*:* for vector bundles 𝓕 and 𝓖, X ↦ Hom_{𝒪(X)}(𝓕(X), 𝓖(X)) is a vector bundle, because for finite projective modules Hom commutes with base change.
- *Initial objects:* if X₀ is an initial object of 𝒞, then 𝓕 ↦ 𝓕(X₀) is an equivalence from Crys(𝒞, 𝒪) to 𝒪(X₀)-modules, and from Vect(𝒞, 𝒪) to finite projective 𝒪(X₀)-modules. The inverse is M ↦ (X ↦ 𝒪(X) ⊗ M).

**5.7 ✔ (crystals and descent data, modulo J_Xⁿ).** Let 𝒞 be a category with a functor U: 𝒞 → Prism^b, X ↦ (A_X, I_X), and 𝒦 a class of morphisms of 𝒞, which contains the identities, such that

- (C1) U maps 𝒦 to covers;
- (C2) for X → Y in 𝒦 and any X → X′ the pushout Y ⊔_X X′ exists, X′ → Y ⊔_X X′ is in 𝒦, and U preserves this pushout.

Let 𝒪_n be the functor X ↦ A_X/J_Xⁿ, where J_X = (p) + I_X.

(a) 𝒫(R) and 𝒫(R/A) with all covers satisfy (C1) and (C2).

(b) Let S be an object of 𝒞 such that the coproducts S^(1) = S ⊔ S and S^(2) = S ⊔ S ⊔ S exist, and

- (C3) for every X there is an object C with a map X → C in 𝒦 and a map S → C.

Then Crys(𝒞, 𝒪_n) is equivalent to the category of 𝒪_n(S)-modules with a descent datum over 𝒪_n(S^(•)). Under this equivalence vector bundles correspond to finite projective modules.

Here a *descent datum* on an 𝒪(S)-module M, for a functor 𝒪 to rings, is an isomorphism ε: p₀^*M → p₁^*M over 𝒪(S^(1)) with δ₁₂^*ε∘δ₀₁^*ε = δ₀₂^*ε over 𝒪(S^(2)). The maps p₀, p₁: S → S^(1) are those of the coproduct, δ_{ij}: S^(1) → S^(2) is the map (i-th, j-th), and f^*M = 𝒪(X) ⊗_{𝒪(S)} M for f: S → X. The equivalence sends 𝓕 to 𝓕(S) with ε = c_{p₁}^{−1}c_{p₀}, where c_f: f^*𝓕(S) → 𝓕(X) is the base change isomorphism.

(c) A crystal of 𝒪_n-modules satisfies the sheaf condition for the morphisms in 𝒦. On 𝒫(R) and 𝒫(R/A) it is a sheaf for the flat topology.

*Proof.* (a) is 5.3 and 5.5(a).

(b) The proof has two steps. Let 𝒞° be the full subcategory of the objects that receive a map from S.

*Step 1: crystals on 𝒞° are modules with a descent datum.* This holds for every functor 𝒪 to rings. The cocycle condition for c_{p₁}^{−1}c_{p₀} follows from functoriality. Let (M, ε) be given. For f, f′: S → X let [f, f′]: S^(1) → X be the induced map, and ε_{f,f′} = [f, f′]^*ε: f^*M → f′^*M. Pulling back the cocycle condition along [f, f′, f″]: S^(2) → X gives ε_{f′,f″}ε_{f,f′} = ε_{f,f″}. In particular the isomorphism ε_{f,f} is idempotent, so it is the identity. For every X in 𝒞° choose f_X: S → X, with f_S = id. Put 𝓕(X) = f_X^*M, and for a: X → Y let c_a = ε_{af_X,f_Y}: a^*f_X^*M → f_Y^*M. As b^*ε_{f,f′} = ε_{bf,bf′}, we get c_{ba} = c_b∘b^*c_a. The descent datum of 𝓕 is ε_{f_C,p₁}ε_{p₀,f_C} = ε for C = S^(1). For morphisms: α: 𝓕 → 𝓖 is determined by α_S, because 𝓕(X) ≅ f^*𝓕(S). Conversely, if α_S commutes with the descent data, define α_X by f^*α_S for some f: S → X. It does not depend on f, by pulling back the compatibility along [f, f′]. So α commutes with all c_a.

*Step 2: restriction from 𝒞 to 𝒞° is an equivalence for 𝒪 = 𝒪_n.* We use only the following: the values of 𝒪_n on X → Y in 𝒦 are faithfully flat, and it maps the pushouts in (C2) to tensor products. This is 5.1(a) and 5.3(b). For any X choose C as in (C3). Then C, C ⊔_X C and C ⊔_X C ⊔_X C are in 𝒞°, and a crystal 𝓕 on 𝒞° gives a descent datum for the faithfully flat map 𝒪_n(X) → 𝒪_n(C). It comes from a unique 𝒪_n(X)-module 𝓕(X), the equalizer of 𝓕(C) ⇉ 𝓕(C ⊔_X C). For Z in 𝒞° and X → Z the map 𝓕(X) → 𝓕(Z) is obtained on the cover Z → C ⊔_X Z and descends, by the sheaf condition (c) for 𝓕 on 𝒞°. An element of 𝓕(X) is the same as a compatible family of elements of the 𝓕(Z). This gives the maps 𝓕(X) → 𝓕(Y), their composition and the morphisms of crystals without choices, and the base change property can be checked after a cover.

For vector bundles: if M is finite projective, so are the f^*M. A module over 𝒪_n(X) is finite projective if its base change along the faithfully flat map to 𝒪_n(C) is, because finite projective means finitely presented and flat, and both descend.

(c) Let X → Y be in 𝒦 and 𝓕 a crystal. By (C2) and base change the sequence 𝓕(X) → 𝓕(Y) ⇉ 𝓕(Y ⊔_X Y) is the sequence M → B ⊗ M ⇉ B ⊗ B ⊗ M for the faithfully flat map 𝒪_n(X) → B = 𝒪_n(Y), which is an equalizer. For a finite product X = ∏ Y_i the module 𝓕(X) is the product of its base changes to the factors 𝒪_n(Y_i), which are the 𝓕(Y_i). So 𝓕 is a sheaf by 5.5(b). ∎

*Remark.* For the site without log structures (C1) and (C2) hold for every R. What remains for a given R is an object S that covers, with its self-coproducts. For the Breuil–Kisin prism of 𝒪_K the coproducts are prismatic envelopes, whose flatness is not in Tau Ceti. This is stage 5, where the chart may be trivial: see 7.6 and 7.7.

### Vector bundles over the rings A_X

**5.8 ✔ (vector bundles and their reductions).** Let A be a ring that is complete for a finitely generated ideal J. Then M ↦ (M/JⁿM)_n is an equivalence between finite projective A-modules and systems of finite projective A/Jⁿ-modules M_n, n ≥ 1, with isomorphisms M_{n+1}/Jⁿ ≅ M_n.

*Proof.* A finite projective module is a direct summand of some A^r, so it is complete. Hence Hom_A(M, M′) = lim Hom(M/Jⁿ, M′/Jⁿ), and the functor is fully faithful. Let (M_n) be a system. Choose a surjection π_1: (A/J)^r → M_1. As free modules are projective, there are compatible lifts π_n: (A/Jⁿ)^r → M_n, and by Nakayama they are surjective, since J is nilpotent on M_n. We construct compatible sections s_n of π_n. Let s_n be given, and let s′ be any section of π_{n+1}. Then s_n − (s′ mod Jⁿ) is a map M_n → ker π_n. As M_{n+1} is projective and ker π_{n+1} → ker π_n is surjective, it lifts to a map d: M_{n+1} → ker π_{n+1}. Put s_{n+1} = s′ + d. The idempotents e_n = s_n π_n are compatible, so they define an idempotent matrix e over A = lim A/Jⁿ. The module M = eA^r is finite projective with M/JⁿM = M_n. ∎

This is Stacks, Tag 0D4B. Tau Ceti has the lifting from A/J to A (`exists_finite_projective_lift`).

**5.9 ✔ (Čech description of vector bundles; [FC, 2.7], [III, §7.2(3)]).** Let 𝒞, U, 𝒦 and S be as in 5.7(b), and 𝒪(X) = A_X. Then 𝓕 ↦ 𝓕(S) is an equivalence between Vect(𝒞, 𝒪) and finite projective A_S-modules M with a descent datum, that is an isomorphism ε: p₀^*M ≅ p₁^*M over A_{S^(1)} that satisfies the cocycle condition over A_{S^(2)}. Every 𝓕 in Vect(𝒞, 𝒪) satisfies the sheaf condition for 𝒦, and on 𝒫(R) and 𝒫(R/A) it is a sheaf.

*Proof.* All A_X are complete by B1. By 5.8 a vector bundle 𝓕 is the same as a system of vector bundles 𝓕_n over 𝒪_n with 𝓕_{n+1}/J_Xⁿ ≅ 𝓕_n. (Let 𝓕(X) = lim 𝓕_n(X) for such a system. The base change map for f: X → Y is a map between finite projective A_Y-modules, which is an isomorphism modulo all J_Yⁿ, so it is an isomorphism.) In the same way a finite projective module M with a descent datum is the same as a system of such objects modulo J_Sⁿ: the modules p_i^*M are finite projective over A_{S^(1)}, so maps between them, and equations between maps over A_{S^(2)}, can be given modulo all powers. So the claim follows from 5.7(b) for all n. The sheaf condition is the limit of 5.7(c). ∎

*Remarks.*

1. No Noetherian hypothesis is needed, and no flatness of S → S^(1). For modules that are only finitely generated one would need it.
2. *One cover.* Let X → Y be a cover of bounded prisms. In the category of prisms under X the object Y satisfies the conditions, with 𝒦 the covers, and X is initial. So finite projective A_X-modules are the same as finite projective A_Y-modules with a descent datum over the rings of Y ⊔_X Y and Y ⊔_X Y ⊔_X Y. This is the descent of vector bundles along covers that is used in the proof of [FC, 2.7].

### F-crystals

**5.10 ✔ (inverting I).** Let (A, I) be a prism. For n ≥ 0 let I^{−n} = Hom_A(Iⁿ, A). Since I is invertible, the maps I^{−n} → I^{−n−1} given by restriction to I^{n+1} are injective, and the union A[1/I] of the I^{−n} is an A-algebra. It is flat over A.

(a) I·A[1/I] = A[1/I], and for every A-algebra T with IT = T there is exactly one map A[1/I] → T of A-algebras. If I = (d), then A[1/I] = A[1/d].

(b) Let 𝒞, U and 𝒦 satisfy (C1) and (C2), and let 𝓕 be a vector bundle on 𝒞 over X ↦ A_X. Then 𝓕[1/I]: X ↦ A_X[1/I_X] ⊗ 𝓕(X) satisfies the sheaf condition for 𝒦.

*Proof.* (a) As I ⊗ I^{−1} → A is an isomorphism, 1 lies in I·I^{−1}. Let IT = T. Then I ⊗ T → T is a surjection between invertible T-modules, so it is an isomorphism, and so is Iⁿ ⊗ T → T. For y ∈ I^{−n} let g(y) be the image of 1 under T ≅ Iⁿ ⊗ T → T, where the second map is y ⊗ id. This is a map of algebras. For uniqueness write 1 = Σ b_j t_j with b_j ∈ Iⁿ and t_j ∈ T. As b_j y = y(b_j) ∈ A, any g satisfies g(y) = Σ y(b_j)t_j. The last statement holds because A[1/d] has the same universal property.

(b) Write L_X = A_X[1/I_X]. The map 𝓕(X) → L_X ⊗ 𝓕(X) is injective, because A_X → L_X is and 𝓕(X) is flat. We use this for all objects without mention, and that 𝓕 satisfies the sheaf condition by 5.9. (That proof uses only (C1) and (C2).) Let X → Y be in 𝒦.

*Injectivity.* Let z ∈ L_X ⊗ 𝓕(X) map to 0 over Y. For some n all bz with b ∈ I_Xⁿ lie in 𝓕(X), and they map to 0 in 𝓕(Y), so bz = 0. As I_XⁿL_X = L_X, we get z = 0.

*Existence.* Let y ∈ L_Y ⊗ 𝓕(Y) have equal images under any two maps Y ⇉ Z that agree on X. For some n we have by ∈ 𝓕(Y) for all b ∈ I_Xⁿ. The element by has the same property as y, so it is the image of some x_b ∈ 𝓕(X). Write 1 = Σ t_j b_j with t_j ∈ L_X and b_j ∈ I_Xⁿ. Then Σ t_j x_{b_j} maps to Σ t_j b_j y = y. ∎

*In Lean.* A map f: A → L is said to invert I (`IsAwayIdeal`) if IL = L, every element of ker f is killed by a power of I, and every element of L is mapped to f(A) by a power of I. For I = (d) this is the localization. This property determines L by (a), and nothing else about A[1/I] is used. The ring itself is constructed without duals, as the subring of ∏_{a ∈ I} A[1/a] of the elements that are mapped to the image of A by a power of I. That I is invertible is used only to show that this ring has the property.

**5.11 ✔ (F-crystals; [FC, 4.1], [III, §§7.4, 7.5]).** Let 𝒞 be a category with a functor U to Prism^b, 𝒪(X) = A_X and L_X = A_X[1/I_X]. As maps of prisms commute with φ, φ^*𝓕: X ↦ A_X ⊗_{φ,A_X} 𝓕(X) is a vector bundle if 𝓕 is one. An *F-crystal* on 𝒞 is a vector bundle 𝓕 with an isomorphism Φ: (φ^*𝓕)[1/I] ≅ 𝓕[1/I], that is with L_X-linear isomorphisms

  Φ_X: L_X ⊗_{φ,A_X} 𝓕(X) ≅ L_X ⊗_{A_X} 𝓕(X)

that are compatible with all X → Y. A morphism is a morphism of crystals that commutes with Φ. (𝓕, Φ) is *effective* if every Φ_X maps the image of φ^*𝓕(X) into 𝓕(X).

So (𝓕(X), Φ_X) is an object of Tau Ceti's category `FCrystal.OverPrism φ L` for A = A_X and L = L_X, and an F-crystal is a compatible family of such objects. In particular on a category with one object and one morphism the F-crystals are Tau Ceti's F-crystals over a prism.

*Claim.* Let 𝒞, U, 𝒦 and S be as in 5.7(b). Then (𝓕, Φ) ↦ (𝓕(S), Φ_S) is an equivalence between F-crystals on 𝒞 and triples (M, ε, Φ) of a finite projective A_S-module M with a descent datum ε and an object (M, Φ) of `OverPrism` for S, such that ε is compatible with Φ over L_{S^(1)}.

*Proof.* Let 𝒞° be the full subcategory of the objects that receive a map from S.

*Step 1 (morphisms extend).* Let 𝒩 and ℳ be two functors of L_X-modules on 𝒞 as in 5.6, not necessarily crystals, and let ℳ satisfy the sheaf condition for 𝒦. Then every morphism g: 𝒩 → ℳ on 𝒞° extends to exactly one morphism on 𝒞. Indeed, for X choose X → C as in (C3), and let n ∈ 𝒩(X). If two maps C ⇉ Z agree on X, then Z is in 𝒞°, and both images of g_C(n|_C) in ℳ(Z) are g_Z(n|_Z). So g_C(n|_C) comes from exactly one element g_X(n) of ℳ(X), and g_X is linear by uniqueness. It does not depend on C: let X → C₂ be a second choice and P = C ⊔_X C₂. The two elements have the same image g_P(n|_P) in ℳ(P), and ℳ(X) → ℳ(P) is injective, because X → C and C → P are in 𝒦. For X → X′ let C′ = C ⊔_X X′. Then X′ → C′ is in 𝒦 and C′ is in 𝒞°, so g_{X′} can be constructed with C′, and g_X(n)|_{X′} and g_{X′}(n|_{X′}) have the same image in ℳ(C′).

*Step 2 (from 𝒞 to 𝒞°).* Restriction is an equivalence between F-crystals on 𝒞 and on 𝒞°. For vector bundles this is part of the proof of 5.9. The functors (φ^*𝓕)[1/I] and 𝓕[1/I] satisfy the sheaf condition by 5.10(b), as φ^*𝓕 is a vector bundle. By step 1 a morphism Φ between them on 𝒞° extends uniquely to 𝒞. So does Φ^{−1}, and by uniqueness the extensions are inverse to each other. That a morphism 𝓕 → 𝓖 commutes with Φ is an equation between morphisms (φ^*𝓕)[1/I] → 𝓖[1/I], so it can be checked on 𝒞°.

*Step 3 (on 𝒞°).* Every X in 𝒞° has a map f: S → X, and any two come from one map S^(1) → X. As in 5.7(b), a crystal of L_X-modules on 𝒞° is the same as an L_S-module with a descent datum, also for morphisms. If 𝓕 is the vector bundle of (M, ε), then (φ^*𝓕)[1/I] and 𝓕[1/I] are the crystals of the base changes of (M, ε) along φ and along A → A[1/I]. So Φ is the same as an isomorphism of L_S-modules that is compatible with the descent data. ∎

*Remarks.*

1. The proof descends only morphisms over A[1/I], not modules. So descent of modules over completions of A[1/I], as in [FC, 2.7] and [III, §7.2], is not needed.
2. No generator of the ideals I_X is chosen. For Φ with values in 𝓕, and not in 𝓕[1/I], over prisms with a principal ideal, one can choose one after a cover, by 7.4.

**5.12 ✔ (example: R = 𝔽_p).** The prism (ℤ_p, (p)) is an initial object of 𝒫(𝔽_p). So crystals of vector bundles on 𝒫(𝔽_p) are finite free ℤ_p-modules M, and F-crystals are such M with an automorphism of M[1/p].

*Proof.* Let (A, I) be in 𝒫(𝔽_p). Then p = 0 in A/I, so p ∈ I. As A is p-adically complete, there is exactly one ring map ℤ_p → A, and it is a δ-map: this holds on ℤ, and ℤ_p is the completion of ℤ. It maps (p) into I. So there is exactly one map (ℤ_p, (p)) → (A, I). It is compatible with the maps from 𝔽_p, because a ring map from 𝔽_p is unique. The rest is 5.6, and φ = id on ℤ_p. ∎

By rigidity I = pA, so the objects are the crystalline prisms. The relative category 𝒫((A/I)/A) has the initial object (A, I), with F-crystals `OverPrism` for (A, I).

### Tests and Lean files

**5.13 ✔ (tests).**

1. *Flatness (5.1).* ℤ_p⟦x⟧ → ℤ_p, x ↦ 0, with φ(x) = x^p, is a map of prisms for I = (p) that is not flat, because 𝔽_p is not flat over 𝔽_p⟦x⟧.
2. *Pushouts (5.3).* The pushout of two copies of ℤ_p⟨x⟩ over ℤ_p is ℤ_p⟨x, y⟩. It contains Σ pⁿxⁿyⁿ, which is not in the tensor product. So the completion cannot be left out. (This item is not in Lean.)
3. *Topology (5.5).* A projection A × B → A with B ≠ 0 is flat and not a cover. The two projections are a covering family. The empty family covers 0 and nothing else.
4. *The category 𝒫(R).* 𝒫(0) contains only the zero prism: if A/I = 0, then A = I, and A = 0 by completeness. So a crystal on 𝒫(0) is zero.
5. *Crystals (5.6).* On 𝒫(R) the functor X ↦ A_X/I_X is a crystal and not a vector bundle for R = 𝔽_p, since 𝔽_p is not projective over ℤ_p. Let 𝒞 have two objects and one morphism f that is not an identity, with 𝒪 = ℤ_p on both. Then 𝓕 = ℤ_p on both with 𝓕(f) = p is a functor and not a crystal. More generally multiplication by t gives a crystal if and only if t is a unit.
6. *F-crystals (5.11).* On 𝒫(𝔽_p) the F-crystals ℤ_p with Φ = 1, p, p^{−1} are not isomorphic. The first two are effective, the third is not.

**5.14 (Lean files).** The paths are relative to `LogPrismatic/LogPrismatic/`. None of these files mentions log structures. All are in the state "proved, not offered".

| File | Content | Roadmap of Tau Ceti |
|---|---|---|
| `Flat/{TorVanishing,CompletedFree,Kernel,Adic}.lean` | 5.1 | DerivedModuleAlgebra, §1.11; [I], §0.81 |
| `Flat/Family.lean` | families of flat ring maps, for 5.5 (b) | [I], §1.1 |
| `Flat/AwayIdeal.lean` | 5.10, A[1/I] | [III], §7.4 (`IsAwayIdeal`) |
| `Pullback/{Basic,Flat,BaseChange,Quotient}.lean` | base change of modules along a ring map, faithfully flat descent | [III], §7.2 |
| `Pullback/{Edge,Twist}.lean` | base change of descent data | [III], §§7.2, 7.5 |
| `Crystal/{Basic,BaseChange,Quotient}.lean` | 5.6 for any functor to rings, change of coefficients, X ↦ A_X/I_X | [III], §7.1 |
| `Crystal/{Datum,DescentData,Coproduct}.lean` | descent data and crystals, 5.7 (b) if S maps to all objects | [III], §7.2 |
| `Crystal/{Extension,Sheaf,Adic}.lean` | descent along covers, 5.7 (b) and (c), quotients modulo J_Xⁿ | [III], §7.2 |
| `Crystal/{Complete,Reduction,VectorBundle}.lean` | 5.8, 5.9 for restriction to 𝒞° | [III], §7.2 |
| `Crystal/Cech.lean` | 5.7 (b), 5.9 | [III], §7.2 (3) |
| `Crystal/Away.lean` | 5.10 (b) | [III], §7.4 |
| `Crystal/{Inserter,FCrystal,FCrystalDatum}.lean` | 5.11 | [III], §7.5 |
| `Crystal/Initial.lean` | initial objects, comparison with Tau Ceti's F-crystals over a prism | [III], §§7.1, 7.5 |
| `Prismatic/Bounded.lean` | 5.2, flat maps modulo the powers of J_A | [I], §§0.81, 1.1 |
| `Prismatic/{Pushout,Product,BoundedCategory}.lean` | 5.3, 5.4, the category Prism^b | [I], §1.1 |
| `Prismatic/{Site,PrismsOver}.lean` | 5.5 (a), (b) | [I], §§1.1, 1.2 |
| `Prismatic/SiteComparison.lean` | for all bounded prisms, the topology of 5.5 is Tau Ceti's | [I], §1.1 |
| `Prismatic/PrismaticCrystal.lean` | 5.6, 5.9 and 5.11 for a functor to Prism^b | [III], §§7.1, 7.2, 7.5 |
| `Prismatic/Sheaves.lean` | 5.5 (c), 5.7 (c), 5.9 | [I], §1.2; [III], §7.2 |
| `Prismatic/OverFp.lean` | 5.12 | [III], §7.5 |
| `Examples/Site.lean` | 5.13 | |

| Statement | Lean |
|---|---|
| 5.1 | `Prism.IsBounded.isCompletelyFlatModule_iff`, `Prism.IsBounded.isCompletelyFaithfullyFlatModule_iff`; (a) `DerivedDeRham.IsCompletelyFlatModule.isAdicallyFlat`; (b) `IsAdicallyFlat.isCompletelyFlatModule`; step 2 `isZero_Tor_succ_adicCompletion_finsupp`; remark 5 `Prism.Hom.isFlat_iff_forall_reduction`, `Prism.Hom.isFaithfullyFlat_iff_forall_reduction` |
| 5.2 | `Prism.IsBounded.flatBaseChange` |
| 5.3 | `BoundedPrismCat.isFlat`, `BoundedPrismCat.isCover`; (b) `Prism.Hom.exists_pushout`, `BoundedPrismCat.exists_isPushout`, `BoundedPrismCat.isAdicCoverClass` |
| 5.4 | `Prism.pi`, `Prism.IsBounded.pi`, `BoundedPrismCat.isLimitPi`, `BoundedPrismCat.isFlat_proj` |
| 5.5 | `PrismsOver`, `RelativePrismsOver`, `flatTopology`; (b) `mem_flatTopology_iff`, `isSheaf_flatTopology_iff`; comparison with Tau Ceti `flatTopology_id`; (c) `isSheaf_level`, `isSheaf_ring`, `isSheaf_quotient` |
| 5.6 | `OModule`, `OModule.IsCrystal`, `Crystal`, `VectorBundle`; `OModule.restrict`, `OModule.baseChange`; `Crystal.isEquivalence_eval`, `VectorBundle.isEquivalence_eval` |
| 5.7 | (a) `isAdicCoverClass_prismCover`; (b) `Crystal.equivalenceDescentDatum`; (c) `OModule.IsCrystal.isSheaf`, `isSheaf_flatTopology_of_isCrystal_level` |
| 5.8 | `AdicQuotients.exists_reductions`, `AdicQuotients.Reductions.existsUnique`, `VectorBundle.isEquivalence_truncate` |
| 5.9 | `VectorBundle.isEquivalence_restrict`, `VectorBundle.equivalenceVectorBundleDatum`, `PrismaticVectorBundle.cech`, `PrismaticVectorBundle.isSheaf_flatTopology` |
| 5.10 | `IsAwayIdeal`, `AwayIdeal`; (a) `IsAwayIdeal.existsUnique_lift`, `IsAwayIdeal.flat`, `isAwayIdeal_span_singleton`, `AwayIdeal.isAwayIdeal`; (b) `OModule.IsSheaf.baseChange_away` |
| 5.11 | `FCrystal`, `FCrystal.IsEffective`, `PrismaticFCrystal`; step 1 `OModule.existsUnique_extend`; step 2 `FCrystal.isEquivalence_restrict`; step 3 `SelfCoproducts.isEquivalence_toFCrystal`; the claim `FCrystal.equivalenceFCrystalDatum`, `PrismaticFCrystal.cech`; comparison with Tau Ceti `FCrystal.eval`, `FCrystal.isEffective_iff` |
| 5.12 | `PrismsOver.isInitialPadicInt`, `PrismsOver.isCrystalline`, `isEquivalence_eval_vectorBundle_padicInt`, `isEquivalence_eval_padicInt`, `RelativePrismsOver.isInitialBase`, `isEquivalence_eval_base` |

Not formalized: the internal Hom of 5.6, remark 2 of 5.9 (one cover), item 2 of 5.13, and the other remarks. No theorem uses them.

Differences between Lean and the text: conditions (C1) and (C2) are one hypothesis on a class of morphisms (`IsAdicCoverClass`), and for the class of all covers the hypothesis is that U has pushouts along flat maps (`HasFlatPushouts`). The self-coproducts of S are formed in 𝒞°, which is weaker than their existence in 𝒞. In 5.12 for 𝔽_p the rings are in the universe `Type`, because ℤ_p and 𝔽_p are.

*What the roadmaps contain in addition* and is not planned in this stage: higher cohomology (section 10), formal schemes that are not affine, complexes in place of vector bundles, the coefficients A[1/I]^∧_p, tensor products and duals of crystals, and the comparison with vector bundles on the ringed topos.

## 6. Log prisms over a chart

This is stage 4. A chart is a homomorphism θ: P → (R, ·) from a monoid to the base ring, for example ℕ^d → R, e_j ↦ T_j. A log prism over the chart is a prism over R together with the monoid M of all lifts of the elements of P. No sheaves are needed. The main results are:

- all maps are strict, and a map is determined up to isomorphism by its map of prisms (6.4), so the topology and the crystals of section 5 are available for every chart (6.6);
- if the chart consists of units, for example if P = {1}, the theory is the one without log structures (6.7);
- if P = ℕ^N, the objects are given by coordinates (6.8);
- if P is integral, the theory depends only on the log ring P^a → R and not on the chart (6.11).

Further references:

- [DLMS] H. Du, T. Liu, Y. S. Moon, K. Shimizu, *Log prismatic F-crystals and purity*, arXiv:2404.19603.

### Definition and first properties

**6.1 ✔ (definition).** Let θ: P → R be a homomorphism from a monoid P to the multiplicative monoid of a ring R. A *charted log prism* over (R, P) is X = (A, I, M, ρ, π), where

- (A, I, M) is a prelog prism, with α: M → A and δ_log, and (A, I) is bounded;
- ρ: R → A/I is a ring map, and π: M → P is a homomorphism with α(m) mod I = ρ(θ(π(m)));

such that π: M → P is a torsor under 1 + I in the following sense:

- (T1) π is surjective;
- (T2) for every v ∈ 1 + I there is exactly one κ(v) ∈ M with π(κ(v)) = 1 and α(κ(v)) = v;
- (T3) if π(m) = π(m′), there is exactly one k ∈ ker π with m′ = km. Here ker π = π^{-1}(1).

A map X → X′ is a map (g, h) of prelog prisms such that g is compatible with ρ and ρ′, and π′∘h = π. This is the category 𝒞(R, P), and U: 𝒞(R, P) → 𝒫(R) is the functor (A, I, M, ρ, π) ↦ (A, I, ρ).

*Remarks.*

1. As A is complete for (p) + I, the ideal I lies in the Jacobson radical. So 1 + I is a subgroup of A^×, and an element of A is a unit if its image in A/I is one. By the condition on π, α maps ker π into 1 + I. So α: ker π → 1 + I is an isomorphism of groups with inverse κ, and (T3) says that 1 + I acts simply transitively on the fibres of π, by v·m = κ(v)m.
2. *Where this comes from.* If (A, I, M_A) is a log prism in the sense of [K1, 3.3] with integral log structure, and the log structure of A/I has a chart P, then P ×_{Γ(M_{A/I})} Γ(M_A) has these properties, by [DLMS, Lemma 2.1]. The comparison on the level of log rings is 6.10, and with sheaves it is 8.8.
3. The prelog prism (A, I, P) of a lift P → A of the chart is not an object if I ≠ 0, because (T2) fails. One has to add the units 1 + I, see 6.8.

**6.2 ✔ (first properties).** Let X be in 𝒞(R, P).

(a) *(maps of torsors)* Let X′ be a second object with the same (A, I) and ρ, and h: M → M′ a homomorphism over A and over P. Then h is bijective.

(b) *(units)* If π(m) = π(m′) and α(m) = α(m′) is a unit, then m = m′. Moreover α(m) is a unit if ρ(θ(π(m))) is one.

(c) P is integral if and only if M is.

*Proof.* (a) We have h(κ(v)) = κ′(v), by the uniqueness in (T2). Let m′ ∈ M′. By (T1) there is m ∈ M with π(m) = π′(m′), and then m′ = κ′(v)h(m) = h(κ(v)m) for some v. If h(m₁) = h(m₂), then π(m₁) = π(m₂), so m₂ = κ(v)m₁ and h(m₁) = κ′(v)h(m₁). So v = 1 by (T3).

(b) Let m′ = κ(v)m. Then α(m) = vα(m), so v = 1. The second statement is remark 1.

(c) Let P be integral and xm = ym in M. Then π(x) = π(y), so y = kx with k ∈ ker π, and k(xm) = xm. By (T3) k = 1. Conversely let M be integral and pr = qr in P. Choose lifts x, y, m of p, q, r. Then ym = kxm for some k ∈ ker π, so y = kx and q = p. ∎

### Base change

**6.3 ✔ (construction).** Let X = (A, I, M, ρ, π) be in 𝒞(R, P) and g: (A, I) → (B, J) a map of bounded prisms. Let ρ_B: R → A/I → B/J. On M × (1 + J) let

  (κ(v)m, w) ~ (m, g(v)w) for v ∈ 1 + I.

This is the orbit relation of an action of the group 1 + I, and it is compatible with products. Let M_B be the quotient monoid, β[m, w] = g(α(m))w and π_B[m, w] = π(m).

*Proposition.* There is exactly one δ_log on M_B such that g and h₀: M → M_B, m ↦ [m, 1], are compatible with δ_log. With it, g_*X = (B, J, M_B, ρ_B, π_B) is an object of 𝒞(R, P) and (g, h₀) is a map X → g_*X.

*Proof.* The maps β and π_B are well defined, and β[m, w] mod J = ḡ(α(m) mod I) = ρ_B(θ(π(m))).

(T1) is clear. (T2): let π(m) = 1, so m = κ(v). Then [m, w] = [1, g(v)w], and β[1, w] = w. If [1, w] = [1, w′], then w = w′ by applying β. So κ_B(w) = [1, w]. (T3): let π(m) = π(m′) and m′ = κ(v)m. Then [m′, w′] = [m, g(v)w′] = κ_B(g(v)w′w^{-1})[m, w]. If κ_B(u)[m, w] = [m, w], that is [m, uw] = [m, w], there is v ∈ 1 + I with m = κ(v)m and g(v)uw = w. So v = 1 by (T3) for X, and u = 1.

*δ_log.* By 1.7 the structure g∘δ_log on M, with the map g∘α to B, extends to exactly one structure on M·(1 + J). By 1.5 it is a homomorphism G: M × (1 + J) → R(B). (Here R(B) is the monoid of 1.5.) The elements (κ(v), 1) and (1, g(v)) have the same image g(v) ∈ B, which is a unit. As R(B) is a log ring, property (U) shows that G has the same value on them. So G factors through M_B, and this is the δ_log-structure. It is unique, because M_B is generated by the images of M and of 1 + J, and on units δ_log is determined by β. ∎

**6.4 ✔ (all maps are strict and cocartesian).**

(a) Let X → X′ be a map in 𝒞(R, P) over g: (A, I) → (A′, I′), let k: U(X′) → (C, K) be a map in 𝒫(R) and Y in 𝒞(R, P) with U(Y) = (C, K). Composition with X → X′ is a bijection from the maps X′ → Y over k to the maps X → Y over kg.

(b) A map (g, h) in 𝒞(R, P) is an isomorphism if and only if g is. If X → X′ is a map over g, then g_*X ≅ X′ by a unique isomorphism under X and over the identity of A′.

(c) Every map in 𝒞(R, P) is strict in the sense of 2.4.

In other words, U is an opfibration in groupoids: for every X and every map g: U(X) → S there is, up to a unique isomorphism, exactly one map X → X′ over g.

*Proof.* First let X′ = g_*X. Let (kg, h): X → Y be given, and let κ_Y belong to Y. A homomorphism h′: M_B → M_Y over k and P with h′∘h₀ = h has to satisfy h′[1, w] = κ_Y(k(w)), so h′[m, w] = h(m)κ_Y(k(w)). This is well defined because h(κ(v)) = κ_Y(kg(v)). It is compatible with δ_log on the elements [m, 1], because h is, and on [1, w], because there the values of δ_log are determined by the images in C, which are units. So it is compatible on products of these, that is, everywhere.

(b) Let (g, h): X → X′ be any map. By the first case it factors as X → g_*X → X′, where the second map is over the identity. That map is bijective on monoids by 6.2(a), so it is an isomorphism by 2.1(a). If g is an isomorphism, the first case for k = g^{-1} and Y = X gives a map g_*X → X, which is the inverse of X → g_*X by the uniqueness there. So (g, h) is an isomorphism. The converse is clear.

(a) follows from the first case, because X′ ≅ g_*X under X.

(c) By (b) and 2.4 it is enough to consider X → g_*X. By 1.7 the map M_g → M·(1 + J), m ↦ (m, 1), induces an isomorphism of the associated log rings over B. So we have to show the same for the quotient map M·(1 + J) → M_B. Let L be a log ring over B and j: M·(1 + J) → L a homomorphism over B. The elements (κ(v), 1) and (1, g(v)) have the same image in B, a unit, so j has the same value on them by (U). So j factors through M_B. Thus M·(1 + J) and M_B have the same homomorphisms to log rings over B, and the same associated log ring. ∎

*Remarks.*

1. No cancellation in P is used.
2. In [DLMS, after Definition 2.3] the statement (c) appears for the strict site: maps between strict objects are strict, if the log structures are integral.
3. U is not faithful in general: a map consists of g and of the units v by which the lifts change (6.8). Test 3 below has non-trivial automorphisms over the identity of A.

**6.5 ✔ (change of (R, P)).** Let r: R → R′ be a ring map, f: P → P′ a homomorphism and θ′: P′ → R′ with θ′∘f = r∘θ. For X = (A, I, M, ρ, π) in 𝒞(R′, P′) let

  (r, f)^*X = (A, I, M ×_{P′} P, ρ∘r, pr₂), with α(m, p) = α(m) and δ_log(m, p) = δ_log(m).

This is a functor 𝒞(R′, P′) → 𝒞(R, P), it is compatible with U and the restriction 𝒫(R′) → 𝒫(R), and functorial in (r, f). For r = id we write f^*.

*Proof.* α(m) mod I = ρ(θ′(π(m))) = ρ(r(θ(p))) if π(m) = f(p). (T1) holds because π is surjective. The kernel of pr₂ is ker π × {1}, which gives (T2), and (T3) holds in M ×_{P′} P because it holds in M. The restriction of a δ_log-structure along a homomorphism of monoids is one. The rest is clear. ∎

*Remark.* (r, f)^*X has the same prism but in general a different log structure, since the map M ×_{P′} P → M need not be strict. In the language of log structures, it is the one pulled back from (R, P).

### The site over a chart

**6.6 ✔ (pushouts, products, topology and crystals).**

(a) Let X → Y and X → Z be maps in 𝒞(R, P) such that U(X) → U(Y) is flat. Then the pushout Y ⊔_X Z exists and U preserves it.

(b) 𝒞(R, P) has finite products, and U preserves them. The monoid of ∏ X_i is the fibre product of the M_i over P. The final object is (0, 0, P), over the zero prism.

(c) Call a family X → Y_i in 𝒞(R, P) covering if its image in 𝒫(R) is. This defines a Grothendieck topology on the opposite category, the *strict flat topology*. 5.5(b), 5.5(c), 5.7, 5.9 and 5.11 hold for 𝒞(R, P) with the functor U and all covers. In particular, crystals modulo J_Xⁿ and crystals in vector bundles are sheaves, and if S is an object that satisfies (C3) and has self-coproducts, crystals and F-crystals are modules over A_S with descent data.

(d) Let X → Y be a cover in 𝒞(R, P) and Z = Y ⊔_X Y. Then M_X → M_Y ⇉ M_Z is an equalizer.

*Proof.* (a) Let A → B and A → C be the maps of rings and D the pushout in 𝒫(R), which exists by 5.5(a). Let W be the base change of Y along B → D. By 6.4(a) for X → Z the composite X → Y → W, which is over A → C → D, factors through a unique map Z → W over C → D. Let y: Y → T and z: Z → T be maps that agree on X. They give a unique map d: D → U(T) in 𝒫(R). By 6.4(a) for Y → W there is a unique map W → T over d whose restriction to Y is y. Its restriction to Z and z are maps over the same map C → U(T), and they agree on X. So they are equal by 6.4(a) for X → Z.

(b) Let M = {(m_i) ∈ ∏ M_i : π_i(m_i) is independent of i} for a non-empty family, and M = P for the empty one, with the maps π and δ_log = (δ_log(m_i))_i. The ring is ∏ A_i with the ideal ∏ I_i, and 1 + ∏ I_i = ∏ (1 + I_i). (T1) holds since all π_i are surjective, and (T2) and (T3) hold in each component. For the zero ring 1 + I = {0} = {1}, so M → P is bijective. A family of maps T → X_i is the same as a map to this object, by 5.4 and the definition of M.

(c) In 5.5 and 5.7 the category enters only through its pushouts along flat maps and its finite products, which U preserves by (a) and (b), with one exception. In the proof of 5.5(b), the sheaf condition for the family of projections Y = ∏ Y_i → Y_i uses that two maps a, b: Y_i → T that agree on Y are equal. For 𝒞(R, P) this holds because Y → Y_i is surjective on the rings and on the monoids: M_Y → M_{Y_i} is surjective by (T1) for the other factors. The statements 5.7(b), 5.9 and 5.11 only use (C1), (C2) and the assumptions on S.

(d) Let f: A_X → A_Y be the map of rings, which is injective, and let h: M_X → M_Y. If h(m) = h(m′), then m′ = κ(v)m for some v ∈ 1 + I_X, and f(v) = 1 by (T3) in Y. So v = 1. Now let y ∈ M_Y have the same image under p₀, p₁: M_Y → M_Z. Choose m ∈ M_X over π(y). Then y = κ(w)h(m) with w ∈ 1 + I_Y, and p₀(w) = p₁(w) by (T3) in Z. By 5.5(c) for 𝒪 we have w = f(v), and by 5.5(c) for 𝒪̄ v − 1 ∈ I_X. So y = h(κ(v)m). ∎

*Remarks.*

1. *The assumption in stage 3.* U is not faithful here (test 3 in 6.12). In Lean, `isSheaf_flatTopology_iff` and the theorems that use it assume only that the projections of finite products are epimorphisms (`HasEpiProjections`), which holds here and also if U is faithful. The text of section 5 does not need a change.
2. X ↦ M_X is not a sheaf for finite products: on X × Y it is M_X ×_P M_Y and not M_X × M_Y. This is the reason why log structures have to be sheaves, see section 8. On a prism that is a product, different elements of P may be used on different factors.
3. So (C1) and (C2) of 5.7 hold for 𝒞(R, P), for every R and P. An object S as in (C3), with its self-coproducts, is stage 5 (7.6).

### Charts by units, and trivial log structures

**6.7 ✔ (unit charts).** Let θ(P) ⊆ R^×. Then U: 𝒞(R, P) → 𝒫(R) is an equivalence of categories. This holds in particular for P = {1}.

*Proof.* For (A, I, ρ) in 𝒫(R) let M = {(u, p) ∈ A^× × P : u mod I = ρ(θ(p))}, with α(u, p) = u and π(u, p) = p. (T1) holds since A^× → (A/I)^× is surjective, and (T2) and (T3) are clear. As α(M) ⊆ A^×, there is exactly one δ_log, namely δ_log(u, p) = δ(u)u^{-p}. So U is surjective on objects.

Let X, X′ be objects and g: U(X) → U(X′) a map. For m ∈ M an element h(m) of M′ with α′(h(m)) = g(α(m)) and π′(h(m)) = π(m) is unique by 6.2(b). It exists: choose m′ ∈ M′ over π(m). Then α′(m′) and g(α(m)) are units with the same image in A′/I′, so g(α(m)) = vα′(m′) with v ∈ 1 + I′, and h(m) = κ′(v)m′. By uniqueness h is a homomorphism. It is compatible with δ_log, since all images are units. So U is fully faithful. ∎

So crystals, vector bundles and F-crystals on 𝒞(R, {1}) are the same as on 𝒫(R), and the topologies agree. This is the statement that the theory over a trivial chart is the theory without log structures, for the site and not only for the objects as in 2.2. In terms of 2.2: the log ring M^a of an object of 𝒞(R, {1}) is A^×.

### Charts by coordinates

**6.8 ✔ (split objects).** Let (A, I, ρ) be in 𝒫(R).

(a) Let α₀: P → A be a homomorphism with α₀(p) mod I = ρ(θ(p)), and δ_log a δ_log-structure on (A, P, α₀). Then P·(1 + I) = P × (1 + I) with α(p, v) = α₀(p)v, π(p, v) = p and the δ_log-structure of 1.7 gives an object of 𝒞(R, P). We call objects that are isomorphic to one of this form *split*. X is split if and only if π: M → P has a section that is a homomorphism.

(b) Let X and X′ be given by (α₀, δ_log) and (α₀′, δ_log′) on (A, I, ρ) and (A′, I′, ρ′). Then maps X → X′ correspond to pairs (g, v), where g: U(X) → U(X′) is a map in 𝒫(R) and v: P → 1 + I′ a homomorphism with

  g(α₀(p)) = α₀′(p)v(p), g(δ_log(p)) = δ_log′(p) ∗ δ(v(p))v(p)^{-p}, where d ∗ d′ = d + d′ + pdd′.

The composite is (g′, v′)(g, v) = (g′g, v′·g′(v)).

(c) Let P = ℕ^N be the free commutative monoid on a set N, and x_j = θ(e_j). Then every object is split. So 𝒞(R, ℕ^N) is equivalent to the category of the (A, I, ρ, (t_j), (d_j)) with t_j, d_j ∈ A such that

  t_j is a lift of ρ(x_j) and t_j^p d_j = δ(t_j).

Maps are pairs (g, (v_j)) with g in 𝒫(R), v_j ∈ 1 + I′, g(t_j) = t_j′v_j and g(d_j) = d_j′ ∗ δ(v_j)v_j^{-p}.

(d) If A has no p-torsion, d_j is determined by w_j = 1 + pd_j, and the condition in (c) is φ(t_j) = t_j^p w_j. If A′ has no p-torsion, the condition on the maps is g(w_j)v_j^p = w_j′φ(v_j).

*Proof.* (a) The condition on π holds since v ≡ 1 modulo I, and (T1) to (T3) are clear. If s: P → M is a section, restrict δ_log to P along s. Then P × (1 + I) → M, (p, v) ↦ s(p)κ(v), is a map over A and P, and it is compatible with δ_log by the uniqueness in 1.7. It is bijective by 6.2(a). The converse is clear.

(b) A homomorphism h over g and P sends (1, v) to (1, g(v)) and (p, 1) to (p, v(p)) for a homomorphism v: P → 1 + I′, and every v gives one. The two conditions say that h is compatible with α and δ_log on the elements (p, 1). On (1, v) this is automatic. The composite is clear.

(c) Choose m_j ∈ M over e_j. Then e_j ↦ m_j defines a section. A homomorphism ℕ^N → R(A) in the sense of 1.5 is given by the images (t_j, d_j) of the e_j, which are arbitrary elements of R(A). The conditions in (b) need to be checked on the e_j only, because both sides are homomorphisms, to A′ and to R(A′).

(d) As p is regular on A, the condition t_j^p d_j = δ(t_j) is equivalent to p·t_j^p d_j = pδ(t_j) = φ(t_j) − t_j^p. The second statement is the same computation, as 1 + p(d ∗ d′) = (1 + pd)(1 + pd′) and 1 + pδ(v)v^{-p} = φ(v)v^{-p}. ∎

*Example.* The Breuil–Kisin prelog prism of Tau Ceti (`PrelogPrism.breuilKisin`), with ring W(k)⟦u⟧, ideal (E), ℕ → W(k)⟦u⟧, n ↦ uⁿ, and δ_log = 0, gives a split object of 𝒞(𝒪_K, ℕ) for the chart 1 ↦ π, where 𝒪_K = W(k)⟦u⟧/(E) and π is the image of u.

### Log rings, and independence of the chart

In 6.9 to 6.11 monoids P are integral. Test 5 shows that this is needed.

**6.9 ✔ (the associated log ring).** Let P be integral and X = (A, I, M, ρ, π) in 𝒞(R, P). Let θ_A = ρ∘θ: P → A/I, and let P_A^a be the log ring over A/I associated with (A/I, P, θ_A). The map π induces π^a: M^a → P_A^a, [m, u] ↦ [π(m), ū].

(a) (A, I, M^a), with the identity of A/I and π^a, is an object of 𝒞(A/I, P_A^a).

(b) m ↦ ([m, 1], π(m)) is an isomorphism M ≅ M^a ×_{P_A^a} P, where P → P_A^a is p ↦ [p, 1].

*Proof.* π^a is the map of 1.2(c) for M → P → P_A^a over A → A/I. It is compatible with α^a.

(a) (T1): let [p, r] ∈ P_A^a. Choose m ∈ M over p and u ∈ A over r. Then u is a unit, and [m, u] is a preimage.

*Fibres.* Let [m, u] and [m′, u′] have the same image. We show that [m′, u′] = [1, c][m, u] for some c ∈ 1 + I. By 1.2 there are s, t ∈ P such that θ_A(s) and θ_A(t) are units, π(m)s = π(m′)t and ūθ_A(t) = ū′θ_A(s). Let s₀, t₀ ∈ M be lifts of s and t. By 6.2(b) α(s₀) and α(t₀) are units. By (T3) m′t₀ = κ(v)ms₀ for some v ∈ 1 + I. Let c = u′α(s₀)v/(uα(t₀)). Then c ≡ 1 modulo I. Since s₀, t₀ and κ(v) have unit images,

  [m′, u′] = [m′t₀, u′α(t₀)^{-1}] = [κ(v)ms₀, u′α(t₀)^{-1}] = [m, u′α(t₀)^{-1}α(s₀)v] = [m, cu].

(T2): for v ∈ 1 + I the element [1, v] is in the kernel and has the image v. By the last step for [m, u] = 1 every element of the kernel is of the form [1, c] with c ∈ 1 + I, and α^a[1, c] = c. (T3): existence is the last step. For uniqueness, M is integral by 6.2(c), so M^a is by 1.2(e).

(b) Both sides are objects of 𝒞(R, P): the right side is the restriction of (a) along (ρ, P → P_A^a), by 6.5. The map is a homomorphism over A and P. So it is bijective by 6.2(a). ∎

**6.10 ✔ (charted log prisms are strict log prisms, on the level of log rings).** Let N be an integral monoid and (A, I, N) a prelog prism with bounded (A, I) such that (A, N, β) is a log ring. Then 1 + I ⊆ A^× = N^×. Let N̄ = N/(1 + I) be the quotient by this action, with β̄: N̄ → A/I. This is the restriction of the log structure to A/I.

(a) (A/I, N̄, β̄) is a log ring with N̄ integral, and (A, I, N) with id and N → N̄ is an object of 𝒞(A/I, N̄).

(b) Let P be integral, and let 𝒮(R, P) be the category of (A, I, N, ρ, σ), where (A, I, N) is as above, ρ: R → A/I is a ring map and (ρ, σ): (R, P) → (A/I, N̄) is a *strict* map of prelog rings. Maps are the maps (g, h) of prelog prisms that are compatible with ρ and σ. Then

  F: 𝒞(R, P) → 𝒮(R, P), X ↦ (A, I, M^a, ρ, p ↦ [p, 1] ∈ P_A^a ≅ M^a/(1 + I))

is an equivalence. An inverse is N ↦ N ×_{N̄} P.

*Proof.* (a) If β̄(n̄) is a unit, so is β(n), and n ∈ N^× = A^×. So the elements of N̄ with unit image are A^×/(1 + I) = (A/I)^×, and N̄ is a log ring. (T1) is clear, (T2) holds since elements of N with unit image are determined by it, and (T3) holds because N is integral. So N̄ is integral by 6.2(c).

(b) By 6.9(a) M^a → P_A^a is the quotient by 1 + I, and (R, P) → (A/I, P_A^a) is strict by definition. So F is defined, and it is a functor by 2.1(b).

*Fully faithful.* Let X, X′ be in 𝒞(R, P) and (g, h̃): F(X) → F(X′) a map. By 6.9(b) M is the set of the (x, p) ∈ M^a × P such that x has the image [p, 1]. A map (g, h) with F(g, h) = (g, h̃) satisfies h(x, p) = (h̃(x), p). This is well defined, because h̃ is compatible with σ and σ′, and it is compatible with α and δ_log, because h̃ is.

*Essentially surjective.* Let (A, I, N, ρ, σ) be in 𝒮(R, P) and X the restriction of the object in (a) along (ρ, σ), so M = N ×_{N̄} P. The projection M → N induces a homomorphism M^a → N over A, by 1.2(c). By strictness P_A^a ≅ N̄, and the homomorphism is compatible with the maps to P_A^a and N̄: this has to be checked on the image of M and on A^×, where it is clear. By 6.2(a), for the objects (A, I, M^a) and (A, I, N) over the chart N̄ → A/I, it is bijective. So F(X) ≅ (A, I, N, ρ, σ). ∎

*Remark.* If in 𝒮(R, P) log rings are replaced by sheaves of monoids on the étale site of Spf A, this is the definition of the strict site in [DLMS, 2.3], up to the assumption there that the log structures are saturated. So 6.10 says that a charted log prism carries exactly the data of a log prism with a strict map to (R, P), as far as it is visible on one ring.

**6.11 ✔ (independence of the chart).** Let f: P → Q be a homomorphism of integral monoids over R such that P^a → Q^a is an isomorphism of log rings over R. Then f^*: 𝒞(R, Q) → 𝒞(R, P) is an equivalence of categories, and it commutes with U.

*Proof.* By 6.5 f^* commutes with U. Let f^♯: 𝒮(R, Q) → 𝒮(R, P) be σ ↦ σ∘f. It is well defined by 2.4(b), as f is strict.

*f^♯ is an isomorphism of categories.* Let (A, I, N, ρ) be given and σ: P → N̄ strict over ρ. As N̄ is a log ring, σ extends uniquely to P^a → N̄ over ρ, by 1.2(c). So the homomorphisms P → N̄ over ρ correspond to those of P^a ≅ Q^a, and then to those of Q. Hence there is exactly one σ_Q: Q → N̄ over ρ with σ_Q∘f = σ. It is strict by 2.4(b). A map (g, h) that is compatible with the σ is compatible with the σ_Q, by the same uniqueness for homomorphisms Q → N̄′ over R → A′/I′.

*Comparison.* For X in 𝒞(R, Q) the projection M ×_Q P → M induces a homomorphism (M ×_Q P)^a → M^a over A. It is compatible with the isomorphism P_A^a ≅ Q_A^a, so it is bijective by 6.2(a), with 6.9(a) for both objects. So F∘f^* ≅ f^♯∘F. By 6.10 both functors F are equivalences, so f^* is one. ∎

*Corollaries.* All monoids are integral. In each case the equivalence commutes with U, so covers, crystals and F-crystals correspond.

1. *Only the log ring matters.* 𝒞(R, P) and 𝒞(R, P^a) are equivalent. So two charts of the same log ring over R have equivalent categories.
2. *Units may be added or removed.* Let G be a group with a homomorphism G → R^×. Then 𝒞(R, P × G) and 𝒞(R, P) are equivalent, because P → P × G is strict. This is 1.7, whose proof works for every homomorphism G → R^×. For P = {1} this is a case of 6.7. By 1.3, coordinates x_j ∈ R^× may be left out of a chart ℕ^N.
3. *Charts that agree up to units.* Let θ, θ′: ℕ^N → R with θ′(e_j) = u_jθ(e_j) and u_j ∈ R^×. Then the two categories are equivalent: e_j ↦ [e_j, u_j] is a strict map from the chart θ′ to the log ring (ℕ^N)^a of θ, because it induces an isomorphism on associated log rings with inverse e_j ↦ [e_j, u_j^{-1}].

### Tests and Lean files

**6.12 ✔ (tests).**

1. *Trivial chart.* For R = 𝔽_p and P = {1} the prism (ℤ_p, (p)) with M = 1 + pℤ_p is an initial object, by 6.7 and 5.12.
2. *Zero chart: δ_log is extra data.* Let R = 𝔽_p, P = ℕ and θ(1) = 0. The objects over the prism (ℤ_p, (p)) are given by (t, d) with t ∈ pℤ_p and t^p d = δ(t) = (t − t^p)/p. If t ≠ 0, then t^{p−1}(1 + pd) = 1, which is impossible. So t = 0, and d ∈ ℤ_p is arbitrary. By 6.8(d) the isomorphisms from (0, d) to (0, d′) are the v ∈ 1 + pℤ_p with (1 + pd)v^{p−1} = 1 + pd′. As v ↦ v^{p−1} is bijective on 1 + pℤ_p, there is exactly one. So all these objects are isomorphic, by unique isomorphisms, although t = 0 in all of them. (In Lean: t = 0, and every endomorphism is the identity.) A definition of maps that forgets δ_log would give 1 + pℤ_p as the automorphism group. None of these objects maps to an object with t ≠ 0, so they are not initial objects.
3. *U is not faithful.* Let A = ℤ_p⟦q − 1⟧ with φ(q) = q^p and I = ([p]_q), the q-de Rham prism, R = A/I = ℤ_p[ζ_p] and P = ℕ with θ(1) = 0. The object with t = 0 and d = 0 has as automorphisms over the identity of A the v ∈ 1 + I with φ(v) = v^p. One of them is q^p = 1 + (q − 1)[p]_q ≠ 1.
4. *Strictness in 6.11 is needed.* Let f: {1} → ℕ, a map over R from the trivial chart to the zero chart of test 3. It is not strict. The functor f^* forgets the log structure, since 𝒞(R, {1}) ≅ 𝒫(R) by 6.7. So it is faithful only if U is, and by test 3 it is not an equivalence.
5. *Integrality in 6.9 is needed.* Let P = {0} ∪ A^×, with the inclusion α₀: P → A as lift of the chart P → A/I, and M = P × (1 + I). For u ∈ 1 + I we have (u, 1)(0, 1) = (0, 1) in M, and [(u, 1), 1] = [1, u] in M^a. So [1, u] fixes [(0, 1), 1], and if 1 + I ≠ {1}, it does not act freely on M^a. This is a statement on rings and monoids. A log prism with this property is given by the prism of test 3 and the monoid P generated by a and s with as = a, with α₀(a) = 0, α₀(s) = q^p and δ_log = 0.
6. *Unit chart.* For θ: ℕ → R with θ(1) = u ∈ R^× the monoid of an object is the set of (a, n) ∈ A^× × ℕ with a a lift of ρ(uⁿ). For any lift t of ρ(u) we have δ_log(t, 1) = δ(t)t^{-p}. So t is no extra datum up to a unique isomorphism, in contrast to test 2.
7. *The Breuil–Kisin prism* is an object, by the example in 6.8. Its reduction M/(1 + I) is the chart ℕ → 𝒪_K, 1 ↦ π, and not ℕ × 𝒪_K^×.
8. *(T2) is needed.* The prelog prism (A, I, P) of a lift of the chart is not an object for I ≠ 0. If it were allowed, there would be no map over P between the prelog prisms of two different lifts t_j and t_jv_j, although they give the same log structure.

In Lean, test 2 does not contain the isomorphism between two values of d, test 6 is the statement that two objects over isomorphic prisms are isomorphic, and test 7 does not contain the reduction.

**6.13 (Lean files).** Paths are relative to `LogPrismatic/LogPrismatic/`. All files are in the state "proved, not offered". Tau Ceti's roadmaps have no exact counterpart of charted log prisms. The nearest item is [IV], §8.9.

| File | Content |
|---|---|
| `Log/LiftChart.lean` | (T1) to (T3) for a prelog ring with an ideal in the Jacobson radical, without δ: 6.2, the monoids in 6.3 and 6.5, 6.4(c), 6.9(a) |
| `Log/Reduction.lean` | the quotient N/(1 + I) of a log ring: 6.10(a); homomorphisms along strict maps |
| `Category/OpfiberedInGroupoids.lean` | functors that are opfibered in groupoids, and pushouts along them; no rings |
| `Prismatic/Log/Charted.lean` | 6.1, the category 𝒞(R, P), 6.4(c), 6.5 |
| `Prismatic/Log/ChartedBaseChange.lean` | 6.3, 6.4(a), (b) |
| `Prismatic/Log/ChartedSite.lean` | 6.6 |
| `Prismatic/Log/UnitChart.lean` | 6.7 |
| `Prismatic/Log/Split.lean` | 6.8 |
| `Prismatic/Log/StrictLogRing.lean` | 𝒮(R, P), 6.9(b), 6.10(b) |
| `Prismatic/Log/ChangeOfChart.lean` | 6.11 with its corollaries |
| `Examples/ChartedLogPrism.lean` | 6.12 |

In addition `Prismatic/PrismsOver.lean` has the objects, maps and finite products of 𝒫(R) in terms of rings, and `Prismatic/{Site,Sheaves}.lean` are changed as in remark 1 of 6.6.

| Statement | Lean |
|---|---|
| 6.1 | `IsLiftChart`, `ChartedLogPrism`, `ChartedLogPrism.toPrismsOver`, `ChartedLogPrism.toPrelog` |
| 6.2 | (a) `IsLiftChart.bijective_of_hom`; (b) `IsLiftChart.eq_of_apply_eq`, `IsLiftChart.isUnit_apply`; (c) `IsLiftChart.isCancelMul`, `IsLiftChart.isCancelMul_chart` |
| 6.3 | `IsLiftChart.BaseChange`, `IsLiftChart.BaseChange.isLiftChart`, `ChartedLogPrism.pushforward`, `ChartedLogPrism.toPushforward` |
| 6.4 | (a) `ChartedLogPrism.existsUnique_desc`, and the instance of `IsOpfiberedInGroupoids`; (b) `ChartedLogPrism.isIso_iff`; (c) `IsLiftChart.isStrict`, `ChartedLogPrism.strict_toPrelog_map` |
| 6.5 | `IsLiftChart.restrict`, `ChartedLogPrism.restrict`, `ChartedLogPrism.restrict_comp_toPrismsOver` |
| 6.6 | (a) the instance of `HasFlatPushouts`, from `IsOpfiberedInGroupoids.exists_isPushout`; (b) `ChartedLogPrism.pi`, `ChartedLogPrism.isLimitPi`; (c) `flatTopology (ChartedLogPrism.toPrism p θ)`, and the instances of `HasFiniteProducts`, `PreservesFiniteProducts` and `HasEpiProjections`, which are the assumptions of the theorems in 5.14; (d) `ChartedLogPrism.isSheafForMap_monoid` |
| 6.7 | `ChartedLogPrism.isEquivalence_toPrismsOver`, `ChartedLogPrism.trivialChartEquivalence` |
| 6.8 | (a) `ChartedLogPrism.split`, `ChartedLogPrism.exists_iso_split_iff`; (b) `ChartedLogPrism.splitHomEquiv`; (c) `CoordLogPrism`, `CoordLogPrism.equivalence`, `CoordLogPrism.homEquiv`, `CoordLogPrism.homEquiv_comp`; (d) `pow_mul_eq_delta_iff`, `mul_pow_eq_iff` |
| 6.9 | (a) `IsLiftChart.logification`; (b) `ChartedLogPrism.toLogify`, which is an isomorphism |
| 6.10 | (a) `Reduction`, `Reduction.isLogRing_toRing`, `Reduction.isLiftChart`; (b) `StrictLogPrism`, `StrictLogPrism.toCharted`, which is an equivalence, `ChartedLogPrism.logify` |
| 6.11 | `ChartedLogPrism.isEquivalence_restrict`, `StrictLogPrism.isEquivalence_restrict`; corollaries 1 to 3 `ChartedLogPrism.logificationEquivalence`, `ChartedLogPrism.addUnitsEquivalence`, `ChartedLogPrism.mulUnitsEquivalence` |

Not formalized: the remarks.

Differences between Lean and the text. None of them weakens a statement.

- *6.4(c)* is proved for any two monoids of lifts over a ring map, by the universal property of the associated log ring, and not through g_*X.
- *6.8(b)* describes the maps from a split object to any object X′: a map g in 𝒫(R) and a homomorphism P → M′ that is a section of M′ → P. If X′ is split too, this is the pair (g, v).
- *6.10(b)* is proved for the functor N ↦ N ×_{N̄} P, which is easier to define. F is given on objects, with the isomorphism X ≅ F(X) ×_{N̄} P.
- *6.11* is proved for a map of charts (R, P) → (R′, P′) that is strict and an isomorphism on the rings. This contains the text, where R = R′. The comparison uses that f^* and f^♯ commute with the functor of 6.10(b), instead of F∘f^* ≅ f^♯∘F.

*Replacing parts of this section.* When Tau Ceti has log prisms with sheaves, 6.10 is the statement that connects them with 𝒞(R, P). The later stages use only 6.4, 6.6, 6.8 and 6.11, and not the construction in 6.3.

*What is left to stage 5.* An object S over which every other object has a cover, its self-coproducts, and their flatness. By 6.8(b) a map from a split object to X consists of a map of prisms over R and a homomorphism v: P → 1 + I. So for S on a prism (A, I) with P = ℕ^N, the self-coproduct has to be a prismatic envelope of A ⊗ A with the units v_j adjoined. This is section 7.

## 7. The log site over a chart

This is stage 5. Stage 4 has the category 𝒞(R, P), its topology, and the definition of crystals. This section supplies the object that covers: a *framed* object S, its self-coproducts S^(n), and their flatness. By 5.7, 5.9 and 5.11 crystals and F-crystals on the site are then modules over A_S with descent data. The main results are:

- one theorem on flatness (7.1), for all bounded prisms and with an elementary proof. It is the only place where envelopes appear;
- if S is framed, every object has a cover that receives a map from S, and S^(n) exists and is flat over S (7.6), so crystals are given by descent data (7.7);
- the usual prisms are framed: the Breuil–Kisin prisms of framed charts, with or without log structure, and the q-de Rham prism (7.8, 7.9);
- the crystals on 𝒞(R, P) and on suitable full subcategories, for example that of the transversal prisms with a principal ideal, are the same (7.10).

The first three hold with and without log structures, so they also complete section 5.

References: [MW] Y. Min, Y. Wang, *Hodge–Tate crystals on the logarithmic prismatic sites of semi-stable formal schemes*, arXiv:2205.08895. The others are listed at the beginning of the file and of sections 5 and 6.

**Notation.** J_A = (p) + I for a prism (A, I), and A_m = A/J_A^m. For c, c′ ∈ A let c ∗ c′ = c + c′ + pcc′, as in 6.8(b).

### Adjoining elements to a prism

**7.1 ✔ (theorem).** Let (A, I) be a bounded prism with I = (d), let N be a set, and let a_j ∈ A and F_j ∈ A[X] for j ∈ N. There are a bounded prism (C, IC) over (A, I) and elements t_j ∈ C with

  t_j ≡ a_j modulo IC and δ(t_j) = F_j(t_j) for all j ∈ N,

such that:

(a) *(universal property)* for every bounded prism (T, IT) over (A, I) with elements t_j′ ∈ T that satisfy the same conditions there is exactly one map C → T of prisms over (A, I) with t_j ↦ t_j′;

(b) *(flatness)* write t_j = a_j + dy_j and y_{j,n} = δⁿ(y_j). For every m ≥ 1 the A_m-module C/J_A^m C is free. A basis are the monomials ∏ y_{j,n}^{e_{j,n}} with 0 ≤ e_{j,n} < p, almost all 0. In particular 1 is in the basis, and (A, I) → (C, IC) is a cover;

(c) if (A, I) is transversal, that is, p is regular on A/I, then so is (C, IC);

(d) for a map (A, I) → (A′, IA′) of bounded prisms, the prism C′ for A′ and the images of the a_j and F_j is the pushout of A′ and C over A.

We need two cases. For log structures a_j = 1 and F_j = c_jX^p with c_j ∈ A. Then the t_j are elements v_j of 1 + IC with δ(v_j) = c_jv_j^p, that is, units with δ_log(v_j) = c_j. Without log structures F_j = 0. Then the t_j are lifts of the classes of the a_j with δ(t_j) = 0.

**7.2 ✔ (the key formula).** Let A be a δ-ring, d, a ∈ A, F ∈ A[X], and let D be a δ-ring over A with an element y. Put y_n = δⁿ(y), d_n = φⁿ(d), w_n = φⁿ(δ(d)) and

  r₀ = δ(a + dy) − F(a + dy), r_n = δⁿ(r₀).

Let S_n ⊆ D be the A-subalgebra generated by y₀, …, y_{n−1}. Then for every n ≥ 0

  r_n ≡ w_n y_n^p + g_n modulo (p, d)D, with g_n ∈ S_n.

We use this for the free δ-ring D = A{y}, that is, the polynomial ring in the y_n.

*Proof.* Recall that

- (δ1) δ(zw) = φ(z)δ(w) + w^pδ(z);
- (δ2) δ(z + w) = δ(z) + δ(w) + G(z, w), where G is a polynomial over ℤ that is divisible by zw.

Let K = (p, d) ⊆ A. As φ(d) = d^p + pδ(d), we have φ(K) ⊆ K, so d_n ∈ K. As δ commutes with φ, δ(d_n) = w_n. By (δ1) and (δ2) we have δ(S_n) ⊆ S_{n+1}. We need two facts.

- (i) If x ∈ S_n, then δ(x^p) ∈ p·S_{n+1}. Indeed, by (δ1) and induction δ(x^m) is m·x^{p(m−1)}δ(x) plus p times an element of S_{n+1}.
- (ii) δ maps S_n + K·S_{n+1} into S_{n+1} + K·S_{n+2}. Let x ∈ S_n and z = ∑ c_i z_i with c_i ∈ K and z_i ∈ S_{n+1}. Then δ(x) ∈ S_{n+1} and G(x, z) ∈ S_{n+1}. Up to elements of S_{n+1}, δ(z) is the sum of the δ(c_i z_i) = φ(c_i)δ(z_i) + z_i^pδ(c_i), and this is in K·S_{n+2} + S_{n+1}.

*Claim.* r_n = d_{n+1}y_{n+1} + w_n y_n^p + s_n with s_n ∈ S_n + K·S_{n+1}.

For n = 0 (δ2) and (δ1) give s₀ = δ(a) + G(a, dy₀) − F(a + dy₀). This is an element of A plus a multiple of d in A[y₀].

Let the claim hold for n. By (δ1) δ(d_{n+1}y_{n+1}) = d_{n+2}y_{n+2} + w_{n+1}y_{n+1}^p. So s_{n+1} is the sum of

- δ(w_n y_n^p) = φ(w_n)δ(y_n^p) + y_n^{p²}δ(w_n), which is in K·S_{n+2} + S_{n+1} by (i);
- δ(s_n), which is in S_{n+1} + K·S_{n+2} by (ii);
- the value of G at d_{n+1}y_{n+1} and w_n y_n^p + s_n, which is divisible by d_{n+1} in S_{n+2};
- the value of G at w_n y_n^p and s_n, which is in S_{n+1}.

This proves the claim, and with it the formula, since d_{n+1} ∈ K. ∎

The proof does not need that D has no p-torsion.

**7.3 ✔ (proof of 7.1).** Let D = A{y_j : j ∈ N}, the polynomial ring over A in the y_{j,n} = δⁿ(y_j). Let r_{j,n} be the element r_n of 7.2 for a_j, F_j and y_j, and K ⊆ D the ideal generated by all r_{j,n}. As δ(r_{j,n}) = r_{j,n+1}, K is stable under δ, and Q = D/K is a δ-ring over A. Let C be the J_A-adic completion of Q. As p ∈ J_A, it is a δ-ring over A (`DeltaRing.adicCompletion` in Tau Ceti). As J_A is finitely generated, C is complete and C/J_A^m C = Q/J_A^m Q.

*Freeness.* Fix m and write B = A_m, so that Q/J_A^m Q = B[y_{j,n}]/(r_{j,n}). Let E be the set of the monomials in (b), B^(E) the free B-module on E, and B[z_{j,n}] a polynomial ring in variables with the same indices. Consider

  Φ: B[z_{j,n}] ⊗_B B^(E) → B[y_{j,n}], z^b ⊗ y^e ↦ r^b y^e.

Here b runs through the exponents with finite support. The map is linear over B[z_{j,n}] if z_{j,n} acts on the target as r_{j,n}. We show that it is bijective. Dividing by all z_{j,n} then gives B^(E) ≅ B[y_{j,n}]/(r_{j,n}), which is the claim.

*m = 1.* Here B = A/(p, d). By 7.2 the image of r_{j,n} in B[y_{j,n}] is w_n y_{j,n}^p + g with g a polynomial in the y_{j,i}, i < n. The element d is distinguished, so the w_n are units. Order the variables of a finite set that with (j, n) contains all (j, i), i < n, so that (j, i) comes before (j, n) for i < n. Let D′ be the polynomial ring in the variables before y = y_{j,n}, and r = w_n y^p + g the relation for it. Then D′[y] is free over D′[y^p] with basis 1, y, …, y^{p−1}, and D′[y^p] = D′[r] is a polynomial ring over D′ in r, since y^p = w_n^{−1}(r − g). By induction on the number of variables Φ is bijective for the variables of such a set. The whole polynomial ring is the union of these.

*m general.* The source and the target of Φ are free B-modules, the ideal J_A B is nilpotent, and Φ is bijective modulo J_A B by the case m = 1. So Φ is surjective by Nakayama for nilpotent ideals. As the target is free, Φ splits, so its kernel is 0 modulo J_A B, and therefore 0.

*(C, IC) is a bounded prism, and (b).* By the last step C/J_A^m C is free over A_m, on a basis that contains 1. So by 5.1(b) C is completely faithfully flat over A. By 2.5(b) and 5.2 (C, IC) is a bounded prism, and (A, I) → (C, IC) is a cover. By r_{j,0} = 0 the elements t_j = a_j + dy_j satisfy the conditions.

*(a)* Let T and the t_j′ be given. By rigidity d generates the ideal IT, and it is regular on T. So t_j′ = a_j + dy_j′ for exactly one y_j′ ∈ T. There is exactly one δ-map D → T over A with y_j ↦ y_j′. It maps r_{j,0} to δ(t_j′) − F_j(t_j′) = 0, and then all r_{j,n} to 0. So it gives a δ-map Q → T. As T is complete for J_T and J_A maps into J_T, it extends to exactly one continuous ring map C → T, which is a δ-map because δ is continuous on both sides. A map of prisms over (A, I) with t_j ↦ t_j′ sends y_j to y_j′, since d is regular on T. It is automatically continuous. So it is this one.

*(c)* Let x ∈ C/dC with px = 0, and let m ≥ 1. The ring C/(d, p^m) is flat over A/(d, p^m), as a quotient of the flat A_m-algebra C/J_A^m C by an ideal of A_m. As p is regular on A/d, the elements of A/(d, p^m) that are killed by p are the multiples of p^{m−1}. By flatness the same holds for C/(d, p^m). So x ∈ p^{m−1}(C/dC) for all m. As (C, IC) is bounded, C/dC is p-adically separated, and x = 0.

*(d)* The two objects have the same universal property among bounded prisms. ∎

*Remarks.*

1. *Comparison with [BS, 3.13].* If C₀ is the completion of A{t_j}/(δ(t_j) − F_j(t_j))_δ, a completed polynomial ring over A in the t_j, then C is the prismatic envelope of (C₀, (d, t_j − a_j)). [BS, 3.13] shows that it is flat for finite N, by base change to a universal prism, twisting with φ and a reduction to divided powers, with simplicial δ-rings. The proof above uses only polynomial rings and nilpotent ideals. It gives a basis, and it does not need that N is finite.
2. The relations are treated modulo J_A^m, so nothing is assumed about p and d, and the universal property holds for all bounded prisms and not only for transversal ones.
3. If d is replaced by another generator, the y_j change by a unit, but not C and the t_j.

**7.4 ✔ (prisms with a principal ideal).** Every bounded prism (A, I) has a cover (A, I) → (A′, IA′) such that IA′ is principal ([BS, 3.1, 3.7(4)]).

*Proof.* I is an invertible ideal. So there are f₁, …, f_r ∈ A that generate the unit ideal and elements x_i ∈ I with f_i I ⊆ (x_i): take ∑ λ_i(x_i) = 1 with x_i ∈ I and linear maps λ_i: I → A, and f_i = λ_i(x_i). For y ∈ I we have λ_i(x_i)y = λ_i(x_i y) = λ_i(y)x_i. In particular every I·A[1/f_i] is principal. Let S_i be the multiplicative set generated by the φⁿ(f_i), n ≥ 0. As φ(S_i) ⊆ S_i, the localization A[S_i^{-1}] is a δ-ring over A (`DeltaRing.localization` in Tau Ceti). Let A_i be its completion for J_A. We have φⁿ(f_i) ≡ f_i^{pⁿ} modulo p, and p is nilpotent in A_m, so φⁿ(f_i) is a unit in A_m[1/f_i]. Hence A_i/J_A^m A_i = A_m[1/f_i], which is flat over A_m. By 5.1(b), 2.5(b) and 5.2 (A_i, IA_i) is a bounded prism that is flat over (A, I). Its ideal is principal, since I·A[S_i^{-1}] is. Let A′ = ∏ A_i, with the product of the ideals (5.4). The map A/J_A → ∏ (A/J_A)[1/f_i] is faithfully flat, because the f_i generate the unit ideal. So (A, I) → (A′, IA′) is a cover. ∎

If I_X is principal and X → Y is a map, then I_Y = I_X A_Y is principal.

### Framed objects

In the rest of this section θ: P → R is a chart as in 6.1 such that

- (P1) P is integral and P^gp is a free abelian group, with basis (b_j)_{j ∈ N}.

This holds for ℕ^N with any set N, and for every fine monoid with torsion-free P^gp. Moreover (x_j)_{j ∈ N′}, with N′ disjoint from N, is a family of elements of R, which may be empty. The x_j are coordinates without log structure. For P = {1} the category 𝒞(R, P) is 𝒫(R) by 6.7, and this is the theory without log structures.

**7.5 ✔ (framings).** Let Y = (A, I, M, ρ, π) be in 𝒞(R, P).

*Definition.* A *framing* of Y is a pair (s, (t_j)_{j ∈ N′}), where

- s: P → M is a homomorphism with π∘s = id and δ_log(s(q)) = 0 for all q ∈ P (a section *of rank one*);
- t_j ∈ A with t_j mod I = ρ(x_j) and δ(t_j) = 0.

Let Fr(Y) be the set of framings. A map (g, h): Y → Y′ induces a map Fr(Y) → Fr(Y′), (s, (t_j)) ↦ (h∘s, (g(t_j))). A *framed object* is an object S with I_S principal and a framing σ of S such that for every Y in 𝒞(R, P) the map Hom(S, Y) → Fr(Y), f ↦ f(σ), is bijective.

(a) π: M → P has a section that is a homomorphism. If s is one, then the others are the maps s·v: q ↦ κ(v(q))s(q) for the homomorphisms v: P → 1 + I, and v is determined by s·v. The homomorphisms P → 1 + I are the families (v_j) in (1 + I)^N, with v_j = v(b_j) for the extension of v to P^gp.

(b) For every section s there is a family (c_j) in A such that s·v is of rank one if and only if δ(v_j) = c_jv_j^p for all j ∈ N. If s is of rank one, then c_j = 0 for all j.

(c) Let S be an object and σ = (s, (t_j)) a framing. If I_S is principal, then S is framed by σ if and only if for every Y and every framing (s′, (t_j′)) of Y there is exactly one map g: U(S) → U(Y) in 𝒫(R) with g(α(s(q))) = α_Y(s′(q)) for q ∈ P and g(t_j) = t_j′ for j ∈ N′.

*Proof.* (a) M is integral by 6.2(c). So M ⊆ M^gp, and κ: 1 + I → M^gp is injective. The map M^gp → P^gp is surjective. If m/m′ is in its kernel, then π(m) = π(m′), because P is integral, so m = κ(v)m′ by (T3). So the kernel is κ(1 + I). As P^gp is free, there is a homomorphism s: P^gp → M^gp that is a section. Let q ∈ P and choose m ∈ M over q. Then s(q) = κ(v)m for some v ∈ 1 + I, so s(q) ∈ M. This gives the section P → M. Let s′ be a second one. By (T3) s′(q) = κ(v(q))s(q) for exactly one v(q) ∈ 1 + I, and v is a homomorphism by uniqueness. Homomorphisms from P to a group are those from P^gp.

(b) The elements of A form a group under ∗ with unit 0. Indeed, c ↦ 1 + pc is multiplicative, 1 + pc is a unit because p is in the Jacobson radical, and −c/(1 + pc) is inverse to c. By definition δ_log: M → (A, ∗) is a homomorphism. So q ↦ δ_log(s(q)) is a homomorphism P → (A, ∗), and it extends to P^gp. Let c_j be the inverse of its value at b_j. On 1 + I we have δ_log(v) = δ(v)v^{−p}. Now s·v is of rank one if and only if the homomorphism δ_log∘v from P^gp to (A, ∗) is the inverse of δ_log∘s, that is, if this holds at the b_j. This is δ(v_j)v_j^{−p} = c_j. If δ_log∘s = 0, then c_j = 0.

(c) By the section s the object S is split, with α₀ = α∘s and δ_log = 0 on P. By 6.8(b), in the form for an arbitrary target (6.13), a map S → Y is a map g in 𝒫(R) with a homomorphism s′: P → M_Y that is a section of π_Y with α_Y∘s′ = g∘α₀ and δ_log∘s′ = 0. So the maps f with f(σ) = (s′, (t_j′)) are the maps g in the statement. ∎

**7.6 ✔ (theorem).** (a) Let Y be in 𝒞(R, P) with I_Y principal. There is a cover Y → Y_fr with a framing of Y_fr that is universal: for every map Y → Z and every framing of Z there is exactly one map Y_fr → Z under Y that maps the given framing to it.

(b) Every Y in 𝒞(R, P) has a cover Y → C such that C has a framing.

Let S be framed by σ.

(c) Every Y has a cover Y → C such that C receives a map from S. So S satisfies (C3) in 5.7 for the class of all covers. If I_Y is principal, then Y_fr is the coproduct of Y and S.

(d) For every n ≥ 0 the coproduct S^(n) of n + 1 copies of S exists in 𝒞(R, P). Let p₀, …, p_n: S → S^(n) be its maps. Through p₀ its prism is the one of 7.1 for A_S, the index set {1, …, n} × (N ⊔ N′), and

  a_{i,j} = 1 and F_{i,j} = 0 for j ∈ N, a_{i,j} = t_j and F_{i,j} = 0 for j ∈ N′.

So it is obtained by adjoining v_{i,j} ∈ 1 + I with δ(v_{i,j}) = 0 for j ∈ N, and t_{i,j} ≡ t_j with δ(t_{i,j}) = 0 for j ∈ N′. We have p_i(σ) = (p₀(s)·v_i, (t_{i,j})_j), where v_i is given by the v_{i,j}, j ∈ N.

(e) Every p_i is a cover, and through p_i the module A_{S^(n)}/J^m is free over A_S/J^m for every m, on a basis that contains 1. If the prism of S is transversal, then so is that of S^(n).

*Proof.* (a) Let s be a section of M_Y → P as in 7.5(a), c_j as in 7.5(b), and a_j ∈ A_Y lifts of ρ(x_j) for j ∈ N′. Apply 7.1 to A_Y with the index set N ⊔ N′, with a_j = 1 and F_j = c_jX^p for j ∈ N, and with these a_j and F_j = 0 for j ∈ N′. This gives a cover A_Y → C and elements v_j ∈ 1 + IC and t_j ∈ C. Let Y_fr be the pushforward of Y along it (6.3), and let s also denote the image of s. The values c_j are compatible with maps, since δ_log is. So (s·v, (t_j)) is a framing of Y_fr by 7.5(b). Let k: Y → Z be a map and (s′, (t_j′)) a framing of Z. By 7.5(a) s′ = k(s)·v′ for exactly one family (v_j′) in 1 + I_Z, and δ(v_j′) = k(c_j)v_j′^p. By 7.1(a) there is exactly one map of prisms C → A_Z over A_Y with v_j ↦ v_j′ and t_j ↦ t_j′. It is a map in 𝒫(R), because R → C/IC factors through A_Y/I_Y. By 6.4(a) it comes from exactly one map Y_fr → Z under Y. It maps the framing to (s′, (t_j′)). Conversely a map with this property maps v_j to v_j′ by the uniqueness in 7.5(a).

(b) By 7.4 there is a cover U(Y) → (A′, IA′) with IA′ principal. Let Y′ be the pushforward of Y along it, and C = Y′_fr. The composite of two covers is a cover by 5.3(a).

(c) The first claim is (b) and the definition of a framed object. If I_Y is principal, the maps Y_fr → Z are by (a) the pairs of a map Y → Z and an element of Fr(Z) = Hom(S, Z).

(d) A map from S^(n) to Z has to be the same as n + 1 elements of Fr(Z). By 7.5(a) and (b) these are the same as an element (s₀, (t_{0,j})) of Fr(Z), that is, a map f₀: S → Z, together with the v_{i,j}′ ∈ 1 + I_Z, for 1 ≤ i ≤ n and j ∈ N, with δ(v_{i,j}′) = 0, and lifts t_{i,j}′ of ρ_Z(x_j) with δ(t_{i,j}′) = 0. The condition on t_{i,j}′ is t_{i,j}′ ≡ f₀(t_j) modulo I_Z. By 7.1(a) these data are the same as a map f₀ with an extension of U(f₀) to the prism C in the statement. By 6.4(a) this is the same as a map from the pushforward of S along A_S → C to Z. So this pushforward is the coproduct. The formula for p_i(σ) is the case Z = S^(n), f = id.

(e) For p₀ this is 7.1(b) and (c). For i ≠ 0 the automorphism of S^(n) that exchanges the factors 0 and i maps p₀ to p_i. ∎

*Remarks.*

1. We do not need, and do not claim, that the coproduct of Y and S exists if I_Y is not principal.
2. (P1) is used in two places. Sections exist, and the homomorphisms P → 1 + I are families of elements. If P^gp has torsion, one would also have to impose equations such as vⁿ = 1 on elements of 1 + I, for which 7.1 is not enough.
3. A framed object is unique up to a unique isomorphism that respects the framings, for given θ and (x_j).
4. *Literature.* For the rings R of [DLMS], that the Breuil–Kisin log prism covers the final object is [DLMS, 2.8] (for the strict site also [MW, 3.16]), and that its coproduct with any object exists and is a cover is [DLMS, 2.9]. The first proof there goes through perfect prisms and quasi-syntomic covers, the second through the log prismatic envelopes of [K1, 3.7, 3.9]. Here both follow from 7.1.

**7.7 ✔ (crystals on the site over a chart).** Let S be a framed object of 𝒞(R, P). With 𝒦 all covers:

(a) crystals of modules over X ↦ A_X/J_Xⁿ on 𝒞(R, P) are the same as modules over A_S/J_Sⁿ with a descent datum over the rings A_{S^(•)}/Jⁿ;

(b) prismatic crystals in vector bundles on 𝒞(R, P) are the same as finite projective A_S-modules with a descent datum over A_{S^(•)}, and they are sheaves for the strict flat topology;

(c) F-crystals on 𝒞(R, P) are the same as finite projective A_S-modules M with a descent datum and an isomorphism Φ: φ^*M[1/I] ≅ M[1/I] that is compatible with it.

(d) Let 𝒞(R, P)° be the full subcategory of the X with I_X principal. It contains S and its self-coproducts, is stable under pushouts along covers, and every X has a cover in it. So (a) to (c) hold for it with the same right-hand sides, and restriction from 𝒞(R, P) to it is an equivalence for these crystals.

*Proof.* (C1) and (C2) hold for 𝒞(R, P) and all covers by 6.6, and (C3) is 7.6(c). The coproducts S^(1) and S^(2) exist by 7.6(d). So (a), (b) and (c) are 5.7, 5.9 and 5.11. For (d): by the statement after 7.4 the subcategory contains Y whenever it contains X and there is a map X → Y. So it is stable under the pushouts, and contains S^(n) and the covers Y_fr of its objects Y. That every X has a cover in it is 7.4 and 6.3. ∎

By 6.11 the left-hand sides depend only on the log ring of the chart. So for two framed objects, for different charts of the same log ring over R, the categories of descent data are equivalent. With 6.7 the same holds for charts by units: they may be used to study the crystals on 𝒫(R).

### Existence of framed objects

**7.8 ✔ (theorem).** Let k be a perfect ring of characteristic p, W = W(k) and Λ = W[P][X_j : j ∈ N′]. Let Λ → Λ′ be formally étale, for example étale, let 𝔞 ⊆ Λ′ be an ideal, and let (A, I) be a bounded prism with I principal. Let l: Λ′ → A be a ring map such that

- Λ′/𝔞ⁿ → A/𝔞ⁿA is bijective for all n, for example the map to the 𝔞-adic completion if 𝔞 is finitely generated;
- 𝔞A ⊆ (p) + I;
- δ(l(q)) = 0 for q ∈ P and δ(l(X_j)) = 0 for j ∈ N′.

Let R = A/I, let θ: P → R and x_j ∈ R be the images of P and the X_j, and let S be the split object of 𝒞(R, P) with ring A given by l: P → A and δ_log = 0. Then S is framed by the section q ↦ (q, 1) and the l(X_j).

More generally, every object S of 𝒞(R, P) with the prism (A, I) is framed by every framing (s, (t_j)) with α(s(q)) = l(q) and t_j = l(X_j). Neither p ∈ 𝔞 nor a δ-structure on Λ′ is needed.

*Proof.* The data are a framing of S. Let Y be in 𝒞(R, P) with ring T, ideal I_T and ρ: R → T/I_T, and let (s, (t_j)) be a framing of Y. Put J = J_T. By 7.5(c) we have to show that there is exactly one map g: A → T of prisms that is compatible with ρ, with g(l(q)) = α(s(q)) for q ∈ P and g(l(X_j)) = t_j. Write ρ_A for the map A → R → T/I_T. We use a fact on lifting. Let B be a ring and 𝔟 an ideal with p ∈ 𝔟.

- (L) If B is 𝔟-adically separated, a ring map Λ′ → B is determined by its reduction Λ′ → B/𝔟 and by the images of P and the X_j. If B is 𝔟-adically complete, then a map Λ′ → B/𝔟 lifts to a ring map Λ′ → B with prescribed images of P and the X_j, if these are compatible with the reduction.

Indeed, W → B/𝔟 lifts uniquely to B, because k is perfect (`WittVector.adicLift` in Tau Ceti). This and the prescribed images give a unique map Λ → B, and it extends uniquely, because Λ′ is formally étale over Λ.

*The map on Λ′.* The composite of ρ_A∘l with T/I_T → T/J sends q to the class of α(s(q)), because α(s(q)) lifts ρ(θ(q)), and X_j to the class of t_j. By (L) for 𝔟 = J it lifts to exactly one map g′: Λ′ → T with g′(q) = α(s(q)) and g′(X_j) = t_j. The two maps from Λ′ to T/I_T given by g′ and by ρ_A∘l agree modulo p and on P and the X_j. As T/I_T is p-adically separated, they are equal by (L) for 𝔟 = (p).

*The map on A.* If x ∈ 𝔞, then l(x) ∈ (p) + I, so ρ_A(l(x)) is divisible by p, and g′(x) ∈ (p) + I_T = J. So g′ is continuous for the 𝔞-adic and the J-adic topology, and it extends uniquely to a continuous ring map g: A → T. The maps A → T/I_T given by g and ρ_A agree on Λ′, and both are continuous, where T/I_T has the p-adic topology. So they are equal. Hence g(I) ⊆ I_T, and g is compatible with ρ.

*g is a δ-map.* A δ-structure on a ring B is the same as a ring map w_B: B → W₂(B), b ↦ (b, δ(b)), that is a section of the first component. We compare the ring maps W₂(g)∘w_A∘l and w_T∘g∘l from Λ′ to W₂(T). Let 𝔟 ⊆ W₂(T) be the ideal of the (a, b) with a ∈ J. It contains p. Its (n+1)-st power is contained in the kernel of W₂(T) → W₂(T/Jⁿ), so W₂(T) is 𝔟-adically separated. The two maps have the same first component, so they agree modulo 𝔟. They send q ∈ P to (α(s(q)), 0), because δ(α(s(q))) = α(s(q))^pδ_log(s(q)) = 0, and X_j to (t_j, 0). By (L) they are equal, so g(δ(a)) = δ(g(a)) for a in the image of Λ′. Now let a ∈ A be arbitrary and n ≥ 1. There is x ∈ Λ′ with a − l(x) ∈ J_A^{n+1}, and δ respects congruences modulo J_A^{n+1} up to J_A^n, and the same for J. So g(δ(a)) ≡ δ(g(a)) modulo Jⁿ for all n.

*Uniqueness.* Let g₁ be a map as required. It is compatible with ρ, so it agrees with g modulo I_T. By (L) for 𝔟 = J it agrees with g on Λ′. It maps 𝔞A into J, so it is continuous, and g₁ = g. ∎

*Remark.* That I is principal and (A, I) is a prism is an assumption on the example. The proof does not use that (A, I) is transversal. It also does not use (P1), which is needed for 7.6.

**7.9 ✔ (examples).** Let k be a perfect ring of characteristic p and W = W(k).

1. *Breuil–Kisin prisms.* Let k be a field, E ∈ W[u] an Eisenstein polynomial of degree e, 𝒪_K = W[u]/E and π the image of u. Let Λ = Λ′ = W[u] with δ(u) = 0, 𝔞 = (p, u^e) and I = (E). Then A = W⟦u⟧, and 𝔞A = (p, E), since E ≡ u^e modulo p. So (W⟦u⟧, (E)) is framed in 𝒞(𝒪_K, ℕ) for the chart 1 ↦ π, with P = ℕ and N′ = ∅. It is also framed in 𝒫(𝒪_K) = 𝒞(𝒪_K, {1}) for x₁ = π, with N′ = {1}. The S^(n) are different: with log structure the units v_i = p_i(u)/p₀(u) are adjoined and v_i − 1 is divided by E, without it p_i(u) − p₀(u) is divided by E.
2. *Framed charts.* Let k be a field, 1 ≤ m ≤ d, and let P′ be an étale algebra over W[T₁, …, T_m, T_{m+1}^±, …, T_d^±], with u = T₁⋯T_m. This ring is a localization of Λ = W[T₁, …, T_d], so Λ′ = P′ is étale over Λ. Let 𝔖_R be the (p, u)-adic completion of P′, E ∈ W[u] an Eisenstein polynomial of degree e and R = 𝔖_R/E. As P′ is étale, the lift φ of the Frobenius with φ(T_j) = T_j^p extends uniquely to A = 𝔖_R, and (A, (E)) is a transversal prism. We call R a *framed chart* over 𝒪_K = W[u]/E. It is the ring of a small affine open subset of a semistable formal scheme, or of a smooth one for m = 1. As E is u^e times a unit modulo p, the ideal 𝔞 = (p, u^e) has 𝔞A = (p, E), and its powers define the same topology as those of (p, u). So 𝔖_R is framed in 𝒞(R, ℕ^d) for the chart e_j ↦ T_j, with P = ℕ^d and N′ = ∅. It is also framed in 𝒫(R), with P = {1} and x_j = T_j, for smooth and for semistable charts. Item 1 is the case m = d = 1 for an Eisenstein polynomial.
3. *The q-de Rham prism.* Let k = 𝔽_p, P = ℤ, Λ = Λ′ = ℤ_p[q^±], 𝔞 = (p, (q − 1)^{p−1}) and I = ([p]_q). As [p]_q ≡ (q − 1)^{p−1} modulo p, we have 𝔞A = (p) + I, and the prism (ℤ_p⟦q − 1⟧, ([p]_q)) is framed over R = ℤ_p[ζ_p] for the chart ℤ → R^×, 1 ↦ ζ_p. By 6.7 the category 𝒞(R, ℤ) is 𝒫(ℤ_p[ζ_p]). So crystals on the prismatic site of ℤ_p[ζ_p] are modules over ℤ_p⟦q − 1⟧ with descent data over the rings that are obtained by adjoining units v_i ≡ 1 modulo [p]_q with δ(v_i) = 0.
4. *The point.* For P = {1}, N′ = ∅ and Λ = A = W, I = (p), the object S = (W, (p)) of 𝒫(k) is framed, and Fr(Y) has one element for all Y. So S is an initial object, and all S^(n) are S. For k = 𝔽_p this is 5.12.
5. *The log point.* Let P = ℕ and θ: ℕ → k, 1 ↦ 0. By item 4 an object of 𝒞(k, ℕ) has exactly one map from (W, (p)) to its prism. A framing consists of an element s(1) of M over 1 ∈ ℕ with δ_log(s(1)) = 0. Its image t in A satisfies t ∈ I and δ(t) = 0. Let S be the split object given by 7.1 for (W, (p)), one index, a = 0 and F = 0, with α₀(1) = t and δ_log = 0. By 7.1(a) and 7.5(c) it is framed. Here y = t/p, and the ring of S is the p-completed divided power algebra of W in y, with φ(y) = p^{p−1}y^p. This example does not have the form of 7.8. The construction works for every initial object of 𝒫(R) with a principal ideal, every chart ℕ^J → R and every family (x_j).

*Proof of the last claim in item 5.* Let 𝔇 be the p-completion of the ring W[y^m/m! : m ≥ 0] ⊆ W[1/p][y] with φ(y) = p^{p−1}y^p, so φ(py) = (py)^p. For m ≥ 1 both φ(y^m/m!) = p^{(p−1)m}y^{pm}/m! and (y^m/m!)^p are divisible by p in 𝔇, since (pm)!/m! is divisible by p^m and (pm)!/(m!)^p by p. So φ lifts the Frobenius, and 𝔇 is a δ-ring without p-torsion, with δ(py) = 0. By 7.1(a) this gives a map from the ring of S to 𝔇. Modulo p the first ring has the basis of 7.1(b), the monomials in the y_n = δⁿ(y) with exponents < p. By induction on n we have y_n = c_n·y^{pⁿ}/(pⁿ)! in 𝔇 with c_n ∈ ℤ_p^×. Indeed y_{n+1} = (φ(y_n) − y_n^p)/p. Here y_n^p = c_n^p·((p^{n+1})!/((pⁿ)!)^p)·y^{p^{n+1}}/(p^{n+1})!, and the quotient of factorials is p times a unit. By the formula above for m = pⁿ, φ(y_n) is y^{p^{n+1}}/(p^{n+1})! times an element of valuation (p−1)pⁿ + pⁿ = p^{n+1} ≥ 2. The products of the y^{pⁿ}/(pⁿ)! with exponents < p are a basis of 𝔇/p. So the map is bijective modulo p, and both rings are p-complete without p-torsion. ∎

### Crystals on full subcategories

**7.10 ✔ (crystals on a full subcategory).** Let P be as in (P1) and G: 𝒟 → 𝒞(R, P) a fully faithful functor such that

- (G1) if X is in 𝒟 and G(X) → Y is a map in 𝒞(R, P) that is flat on prisms, then Y is isomorphic to an object G(X′);
- (G2) all G(X) have a principal ideal;
- (G3) 𝒟 contains an object S such that G(S) is framed.

(a) S has self-coproducts S^(n) in 𝒟, and G maps them to those of G(S). So their universal property holds for all objects of 𝒞(R, P), and not only for those of 𝒟.

(b) The restriction of crystals of modules over X ↦ A_X/J_Xⁿ along G is an equivalence. The same holds for crystals in vector bundles and for F-crystals.

*Proof.* By (G1) the pushouts of flat maps in 𝒞(R, P) are pushouts in 𝒟, so 𝒟 with its covers satisfies (C1) and (C2) of 5.7. Let X be in 𝒟. By 7.6(c) and (G2) the coproduct of G(X) and G(S) exists in 𝒞(R, P), and G(X) maps to it by a cover. By (G1) it comes from 𝒟, and it is the coproduct of X and S there. This gives (C3) for S. It also shows, for X = S and X = S^(1), that S^(1) and S^(2) exist in 𝒟 and that G keeps them, and by induction the same for all S^(n). This is (a), because coproducts are unique.

By 5.7, 5.9 and 5.11 crystals on 𝒟 and on 𝒞(R, P) are modules over A_S with descent data over the A_{S^(•)}. The rings with descent data are the same for both, and restriction along G commutes with the evaluation at S. So restriction is an equivalence. This is (b). ∎

*Example ✔.* The full subcategory of 𝒞(R, P) of the transversal prisms with a principal ideal satisfies (G1) and (G2). Indeed, if (A, I) is transversal and (A, I) → (B, IB) is flat, then (B, IB) is transversal by the proof of 7.1(c), and IB is generated by the image of a generator of I. So if the subcategory contains a framed object, the crystals on it are those on 𝒞(R, P). By 7.9, item 2, this is the case for framed charts. The objects of the subcategory do not cover all objects of 𝒞(R, P), so descent alone does not give the result.

### Tests and Lean files

**7.11 ✔ (tests).**

1. *S^(1) is not S.* If A ≠ 0 and N ≠ ∅, then v_j ≠ 1 in 7.1 for a_j = 1 and F_j = 0: v_j − 1 = dy_j, d is regular on C, and y_j ≠ 0 because it is in a basis of C/J_A C over A/J_A ≠ 0. So for the Breuil–Kisin prism in 𝒞(𝒪_K, ℕ) the maps p₀ and p₁ are different, since p₁(u) = p₀(u)v and u is regular on S^(1). (It is regular on W⟦u⟧ and k⟦u⟧. By 7.1(b) and the argument of 7.1(c), first S^(1)/p has no u-torsion, and then S^(1) has none.)
2. *Not only transversal prisms.* (W, (p)) in items 4 and 5 of 7.9 is not transversal, because p = 0 in W/p. The ring in item 5 is a divided power algebra, as expected from the crystalline theory.
3. *Rank one is needed.* In test 2 of 6.12 a lift s(1) with α(s(1)) = 0 and δ_log(s(1)) = c ≠ 0 is a section that is not of rank one. The equation δ(v) = c′v^p of 7.5(b), with c′ the inverse of c, has one solution v ∈ 1 + pℤ_p, and s·v is of rank one. If Fr(Y) were defined with all sections, the Breuil–Kisin prism would not be framed, because maps are compatible with δ_log, so that its section with δ_log = 0 can only go to sections of rank one.
4. *Not every object has a framing.* Let R = 𝔽_p⟦X⟧ and P = {1}, with the coordinate x₁ = X and without log structure. Let T = ℤ_p⟦X⟧ with φ(1 + X) = (1 + X)^p, and let Y be the prism (T, (p)). A framing of Y is an element t ≡ X modulo p with φ(t) = t^p. Write t = X + pg. The coefficient of X is p(1 + pg₁) in φ(t) = φ(X) + pφ(g), where g₁ is the coefficient of X in g, because φ(X) = (1 + X)^p − 1. In t^p it is p(1 + pg₁)(pg₀)^{p−1}, where g₀ is the constant coefficient. As 1 + pg₁ is a unit, this gives (pg₀)^{p−1} = 1, which is impossible modulo p. So Fr(Y) = ∅, and the cover in 7.6(b) is needed.
5. *With and without log structure.* Over R = k the coordinate 0 without log structure has different framings on one object: over the ring 𝔇 of 7.9, item 5, both t = 0 and t = py ≠ 0 are lifts of 0 with δ(t) = 0. With log structure the values t and t′ of two sections at 1 ∈ ℕ always differ by a unit, by 7.5(a), so t = 0 if t′ = 0. For 𝒪_K the ring S^(1) in 𝒫(𝒪_K) maps to the one in 𝒞(𝒪_K, ℕ), because p₁(u) − p₀(u) = p₀(u)(v − 1). The element (p₁(u) − p₀(u))/E maps to p₀(u)·(v − 1)/E. Modulo (p, u) this is 0, but the element is in a basis modulo (p, u) by 7.1(b). So the map is not injective modulo (p, u), and the two rings are different.
6. *Bases.* ℤ/2 has no basis in the sense of 7.5, so (P1) is not empty. The map c ↦ 1 + pc is a homomorphism from (A, ∗) to A^×.

In Lean, test 1 says that there are two different maps from S to some object, for every chart with N ≠ ∅ and every framed S over a ring A ≠ 0. Test 3 is contained in 7.5(b). Test 4 is the first example, and test 5 consists of the first three sentences, with an object that comes from 7.1. The second example in test 5 is on paper only.

**7.12 (Lean files).** Paths are relative to `LogPrismatic/LogPrismatic/`. All files are in the state "proved, not offered".

| File | Content | Roadmap of Tau Ceti |
|---|---|---|
| `Flat/Triangular.lean` | a polynomial ring in well-ordered variables as a free module over the polynomial ring in a triangular system: the case m = 1 of 7.3 and the passage to general m; no prisms | PerfectoidSpaces, §P4.15.2 |
| `Flat/Dense.lean` | maps E → D with E/Kⁿ → D/KⁿD bijective, and the extension of ring maps along them; no prisms | none |
| `DeltaRing/KeyFormula.lean` | 7.2 | PerfectoidSpaces, §P4.15.2 |
| `Prismatic/CompletedAlgebra.lean` | the completion of a δ-algebra over A with flat reductions is a bounded prism, with its universal property | [I], §1.1 |
| `Prismatic/Adjoin/{Free,Basic}.lean` | 7.1 and 7.3: the basis; the prism C and its universal property | PerfectoidSpaces, §P4.15.2 |
| `Prismatic/Orientable.lean` | 7.4 | [I], §1.1 |
| `Log/GroupBasis.lean` | bases of P^gp, and sections of M → P: 7.5(a) | CrystallineCohomology, CR.5 |
| `DeltaRing/Log/RankOne.lean` | the group (A, ∗) | [IV], §8.1 |
| `Prismatic/Log/Framing.lean` | 7.5 | none |
| `Prismatic/Log/{FramedCover,SelfCoproduct}.lean` | 7.6 | [IV], §§8.9 to 8.20 |
| `Prismatic/Log/FramedCrystal.lean` | 7.7 | [III], §§7.2, 7.5 |
| `DeltaRing/EtaleLift.lean` | (L) in 7.8, and maps that commute with δ; no prisms | [I], §1.1 |
| `Prismatic/Log/{EtaleFrame,StandardFrame}.lean` | 7.8, and its form for the framings by P → A and elements t_j | BreuilKisinModules, Layer 4 |
| `Prismatic/Log/BreuilKisinFrame.lean` | items 1, 3 and 4 of 7.9 | BreuilKisinModules, Layer 4 |
| `Prismatic/Log/InitialFrame.lean` | item 5 of 7.9, over any initial object | none |
| `Crystal/Comparison.lean` | restriction of crystals along a functor that keeps self-coproducts; no prisms | [III], §7.5 |
| `Prismatic/Log/Subcategory.lean` | 7.10 | [III], §7.5 |
| `Examples/FramedLogPrism.lean` | 7.11 | |

| Statement | Lean |
|---|---|
| 7.1 | `BoundedPrismCat.IsSolution`, `BoundedPrismCat.IsUniversalSolution`; (a), (b) `BoundedPrismCat.exists_isUniversalSolution`; (c) `Prism.Hom.IsFlat.isTransversal`; (d) `BoundedPrismCat.IsUniversalSolution.isPushout` |
| 7.2 | `DeltaRing.iterate_delta_sub_mem` |
| 7.3 | `IsTriangular`, `IsTriangular.bijective_of_isNilpotent`, `exists_basis_quotient_span`; `FreeDeltaAlgebra.relationIdeal`, `FreeDeltaAlgebra.exists_basis_of_ker_eq`; `Prism.exists_completion` |
| 7.4 | `BoundedPrismCat.exists_isCover_isOrientable`, `BoundedPrismCat.isOrientable_of_hom` |
| (P1) | `GroupBasis`, `GroupBasis.ofBasis`; examples `GroupBasis.coord`, `GroupBasis.int`, `GroupBasis.trivial` |
| 7.5 | `ChartedLogPrism.Framing`, `ChartedLogPrism.Framing.map`, `ChartedLogPrism.IsFramed`; (a) `IsLiftChart.exists_section`, `ChartedLogPrism.twist`, `ChartedLogPrism.existsUnique_twist`; (b) `StarGroup`, `ChartedLogPrism.rankOneCoeff`, `ChartedLogPrism.deltaLog_twist_eq_zero_iff`; (c) `ChartedLogPrism.isFramed_iff` |
| 7.6 | (a) `ChartedLogPrism.exists_universalFraming`; (b) `ChartedLogPrism.exists_isCover_framing`; (c) `IsFramed.exists_isCover_hom`, `IsFramed.exists_coproduct`; (d) `IsFramed.exists_coproduct_of_framing`, `IsFramed.exists_selfCoproduct`; (e) `IsFramed.exists_selfCoproduct`, `Prism.Hom.IsFlat.isTransversal` |
| 7.7 | `IsFramed.selfCoproducts`; (a) `IsFramed.crystalEquivalence`; (b) `IsFramed.vectorBundleEquivalence`; (c) `IsFramed.fCrystalEquivalence`; (d) `ChartedLogPrism.isEquivalence_restrict_isOrientable`, `ChartedLogPrism.isEquivalence_restrict_vectorBundle_isOrientable`, `ChartedLogPrism.isEquivalence_restrict_fCrystal_isOrientable` |
| 7.8 | `IsAdicDense`, `EtaleLift.hom_ext`, `EtaleLift.exists_lift`, `EtaleLift.map_delta`, `ChartedLogPrism.isFramed_of_etale`; `Prism.logPrism`, `Prism.framing`, `Prism.isFramed_framing`, `Prism.isFramed_framing_coord`, `Prism.isFramed_framing_trivial` |
| 7.9 | 1. `Prism.isFramed_breuilKisin_log`, `Prism.isFramed_breuilKisin`; 3. `Prism.isFramed_qDeRham`; 4. `Prism.isFramed_wittVector`; 5. `ChartedLogPrism.exists_isFramed_of_isInitial`, `exists_isFramed_logPoint` |
| 7.10 | (G1) `IsClosedUnderFlat`; (a) `SelfCoproducts.IsPreservedBy`, `IsFramed.existsUnique_of_selfCoproduct`; (b) `IsFramed.isEquivalence_restrict_of_isClosedUnderFlat` and the same for `vectorBundle` and `fCrystal`; the example `ChartedLogPrism.isTransversalOrientable`, `ChartedLogPrism.isClosedUnderFlat_isTransversalOrientable` |

Here `IsFramed` stands for `ChartedLogPrism.IsFramed`.

Not formalized: the explicit description of S^(n) in 7.6(d) and the freeness in 7.6(e) for n ≥ 2; item 2 of 7.9, whose steps are 7.8 and the existence of φ; the identification of the ring in item 5 of 7.9 with the divided power algebra; the parts of the tests named at the end of 7.11; and the remarks.

Differences between Lean and the text. None of them weakens a statement that is marked ✔.

- *7.2* had a longer proof at first, with derivatives in a universal case without p-torsion. The proof above is the one in Lean.
- *7.3.* The variables are ordered by a well-order, and the induction runs over initial segments, not over finite sets. The completion is a theorem of its own, which is also used for the pushouts in 5.3 and for 7.4.
- *7.5.* In (P1) the basis of P^gp is given by numerators and denominators in P, such that homomorphisms from P to a group correspond to families of values. `GroupBasis.ofBasis` gives such a basis from a basis of P^gp as an abelian group.
- *7.6(d), (e).* S^(n+1) is constructed as the coproduct of S^(n) and S, and p₀ is a cover as a composite of covers. The description by 7.1 is proved for the coproduct of S with any object that has a principal ideal and a framing. This contains S^(1).
- *7.8.* The first version of the proof lifted along T/Jⁿ → T/(I_T + Jⁿ) and needed p ∈ 𝔞 and a finitely generated ideal. The statement above has fewer assumptions.
- *7.9.* The examples are stated over R = A/I, for the prism (A, I). For example, item 3 is over ℤ_p⟦q − 1⟧/[p]_q.

*Replacing parts of this section.* 7.1 is the only statement on envelopes, and 7.5 to 7.10 use only (a) to (d) of it. Tau Ceti has general prismatic envelopes, without a statement on flatness. When it has the flatness of [BS, 3.13], this replaces 7.2 and 7.3 for finite N, except for the basis in (b). The theorems here use only that the map is a cover. The basis itself is used in item 5 of 7.9 and in the tests.

*What is left to stages 6 and 7.* The site here depends on a chart, and its objects have log structures only on global sections. Stage 6 defines log structures as sheaves on Spf A and compares them with 𝒞(R, P), which is section 8. Stage 7 removes the chart, which is section 9: locally on R there is a chart, 6.11 and 8.11 show that the categories do not depend on it, and descent along covers of R glues them. Cohomology is section 10.

## 8. Log structures as sheaves

This is stage 6. So far a log prism over a chart has one monoid M, the lifts of the chart to A. In the literature a log prism has a log structure, that is a sheaf of monoids on the étale site of Spf A. This section defines these log prisms, with a chart modulo I, and shows that they are the same as those of section 6:

- the étale site of Spf A is the category of prisms that are étale over (A, I) (8.1). So a sheaf on it has values on prisms, δ and δ_log make sense everywhere, and no formal schemes are needed;
- 1 + I has no non-trivial torsors on this site (8.3). So sections of the log structure modulo I lift, and the lifts are a torsor under 1 + I (8.6);
- taking the lifts of the chart is an equivalence from the sheaf version 𝒞^sh(R, P) to 𝒞(R, P), for every integral P (8.8). It is compatible with prisms, covers and crystals, so all results of section 7 hold for the strict log prismatic site of the literature over a chart (8.10);
- charts that agree only étale locally on R give the same category (8.11). This is stronger than 6.11, and it is what stage 7 needs.

References: [B] A. Beilinson, *On the crystalline period map*, arXiv:1111.3316. [Ka] K. Kato, *Logarithmic structures of Fontaine–Illusie*. The others are listed at the beginning of the file and of sections 5 to 7.

**Notation.** J = J_A = (p) + I and A_n = A/Jⁿ, as in section 5. If B is a prism over (A, I), its ideal is IB, and B_n = B/JⁿB. Monoids P are integral from 8.6 on.

### The étale site of a prism

**8.1 ✔ (étale maps of prisms).** A map (A, I) → (B, IB) of bounded prisms is *étale* if A_n → B_n is étale for all n. Let E(A, I) be the category of the bounded prisms that are étale over (A, I), with maps over (A, I).

(a) Étale maps are flat. They are stable under composition and pushouts, and a finite product of étale prisms over (A, I) is étale. If B and C are in E(A, I), every map B → C over (A, I) is étale.

(b) Let B be in E(A, I) and T a bounded prism over (A, I). Reduction is a bijection from the maps B → T over (A, I) to the maps B_1 → T_1 of A_1-algebras.

(c) B ↦ B_1 is an equivalence from E(A, I) to the category of étale A_1-algebras.

*Proof.* (a) If all A_n → B_n are étale, they are flat, so A → B is flat by 5.1. The pushout has the rings D_n = B_n ⊗ C_n by 5.3(b), and the ring of a product is the product. The rest is known for étale ring maps, applied to the rings with index n.

(b) *Ring maps.* T is complete for J, so a map B → T of A-algebras is a compatible family of maps B_n → T_n of A_n-algebras. The kernel of T_n → T_1 is nilpotent and A_n → B_n is étale, so the maps B_n → T_n correspond to the maps B_n → T_1, that is, to the maps B_1 → T_1. This is compatible with the change of n.

*They commute with δ.* Let g: B → T be a map of A-algebras. We use the notation of 7.8: w_B: B → W₂(B) is b ↦ (b, δ(b)), and 𝔟 ⊆ W₂(T) is the ideal of the (a, b) with a ∈ J_T. By 7.8, 𝔟^{n+1} is contained in the kernel K_n of W₂(T) → W₂(T_n). The ring maps W₂(g)∘w_B and w_T∘g from B to W₂(T) have the same first component, so they agree modulo 𝔟, and they agree on A, because A → T is a δ-map. They map J_B into 𝔟. So both induce maps B_{n+1} → W₂(T)/𝔟^{n+1} of A_{n+1}-algebras, which agree modulo the nilpotent ideal 𝔟/𝔟^{n+1}. As B_{n+1} is étale over A_{n+1}, they are equal. So the two maps agree modulo K_n for all n, and ⋂ K_n = 0. Hence g is a δ-map. It maps IB into IT, because it is a map over A.

(c) By (b) for T in E(A, I) the functor is fully faithful. Let B̄ be an étale A_1-algebra. There is an étale A-algebra L with L/JL ≅ B̄ [Stacks, Tag 04D1]. Let B be its J-adic completion. As J is finitely generated, B is complete and B_n = L/JⁿL is étale over A_n.

*The δ-structure.* Let K_n be the kernel of W₂(B) → W₂(B_n), and 𝔟 as in (b) for T = B. The ring W₂(B) is complete for the ideals K_n, W₂(B)/𝔟 = B_1, and a power of 𝔟 is contained in K_n. As in (b), étaleness of A_m → B_m for all m shows: if W₂(B) is regarded as an A-algebra by A → W₂(A) → W₂(B), where the first map is w_A, then B → B_1 lifts to exactly one map w: B → W₂(B) of A-algebras. Its first component B → B is a map of A-algebras that lifts B → B_1, so it is the identity. So w is a section of the first component, and B is a δ-ring. By construction A → B is a δ-map.

By 5.1(b) B is completely flat over A. So (B, IB) is a bounded prism by the statement after 5.2, it is étale over (A, I), and B_1 ≅ B̄. ∎

*Remarks.*

1. Tau Ceti has the étale lift L and its completion with the universal property (`EtaleDeformation.nonempty`, `EtaleDeformation.completion`, `EtaleDeformation.completionHomEquiv`), for every finitely generated ideal. New is the δ-structure. This is [BS, 2.18] and [IV, §8.4].
2. By (c) the category depends only on A_1. So E(A, I) is equivalent to the category of affine étale formal schemes over Spf A, over Spf(A/I) and of affine étale schemes over Spec A_1. The same category carries the sheaves on all of them.

**8.2 ✔ (topology and structure sheaves).** A finite family B → C_i in E(A, I) is *covering* if B → ∏ C_i is a cover, that is, if B_1 → ∏ C_{i,1} is faithfully flat. All maps in E(A, I) are flat, so this is the flat topology of 5.5 for the functor from E(A, I) to Prism^b, which has pushouts and finite products by 8.1(a). We call it the *étale topology*. As in 5.5(b), a presheaf G (a covariant functor on E(A, I)) is a sheaf if and only if G(∏ C_i) = ∏ G(C_i) for all finite families, including G(0) = {∗}, and G(B) → G(C) ⇉ G(C ⊔_B C) is an equalizer for every cover B → C.

(a) 𝒪: B ↦ B, 𝒪̄: B ↦ B/IB and I𝒪: B ↦ IB are sheaves. So is 𝒰: B ↦ 1 + IB, which is a sheaf of subgroups of 𝒪^×.

(b) The category E(A, I) is essentially small. So every presheaf F of sets or monoids has an associated sheaf F → F^#. A map F → 𝒢 to a sheaf is the associated sheaf if and only if

- (L1) two elements of F(B) with the same image in 𝒢(B) have the same image in F(C_i) for a covering family B → C_i;
- (L2) for every s ∈ 𝒢(B) there is a covering family B → C_i such that the images of s in 𝒢(C_i) come from F(C_i).

(c) Let g: (A, I) → (A′, I′) be a map of bounded prisms. Then g^*: E(A, I) → E(A′, I′), B ↦ B ⊔_A A′, preserves finite products, pushouts and covering families. So for a sheaf 𝒢 on E(A′, I′) the functor g_*𝒢: B ↦ 𝒢(g^*B) is a sheaf on E(A, I).

*Proof.* (a) For 𝒪 and 𝒪̄ this is 5.5(c). I𝒪 is the kernel of 𝒪 → 𝒪̄, and 𝒰 is its translate. As IB is in the Jacobson radical, 1 + IB is a subgroup of B^×.

(b) Étale A_1-algebras are finitely presented, so up to isomorphism they form a set, and 8.1(c) applies. The rest is general.

(c) By 5.3(b) (g^*B)_1 = B_1 ⊗_{A_1} A′_1, and by 8.1(c) it is enough to know the statements for this functor on étale algebras. ∎

If B is in E(A, I), then E(B, IB) is the category of the objects of E(A, I) under B, by 8.1(a), with the same covering families of these objects. So a sheaf on E(A, I) restricts to one on E(B, IB), and by (L1) and (L2) the associated sheaf of a restriction is the restriction of the associated sheaf.

**8.3 ✔ (1 + I has no torsors).** Let B → C be a cover of bounded prisms, D = C ⊔_B C with the maps p₀, p₁: C → D, and let D′ be the pushout of three copies of C, with the maps p₀₁, p₀₂, p₁₂: D → D′. Let u ∈ 1 + ID be a cocycle, that is

  p₀₂(u) = p₀₁(u)·p₁₂(u).

Then there is v ∈ 1 + IC with u = p₀(v)·p₁(v)^{-1}.

Here p₀₁ ∘ p₀ and p₀₂ ∘ p₀ are the first map C → D′, p₀₁ ∘ p₁ and p₁₂ ∘ p₀ the second, and p₀₂ ∘ p₁ and p₁₂ ∘ p₁ the third.

*Proof.* *Additive cocycles.* Let S → T be a faithfully flat ring map, 𝔞 and 𝔟 ideals of S, and let x ∈ T ⊗_S T with p₀₂(x) = p₀₁(x) + p₁₂(x) be in the ideals generated by 𝔞 and by 𝔟. Then x = p₀(y) − p₁(y) for some y ∈ 𝔞T ∩ 𝔟T. Indeed, there is y ∈ T with x = p₀(y) − p₁(y) by the exactness of the Čech complex. Modulo 𝔞 we have p₀(y) = p₁(y), so by the same exactness for S/𝔞 → T/𝔞T there is a ∈ S with y − a ∈ 𝔞T. In the same way there is b ∈ S with y − b ∈ 𝔟T. So a − b ∈ (𝔞 + 𝔟)T ∩ S = 𝔞 + 𝔟, and a − b = s + t with s ∈ 𝔞 and t ∈ 𝔟. Then y′ = y − (a − s) = y − (b + t) is in 𝔞T ∩ 𝔟T, and p₀(y′) − p₁(y′) = x.

*Approximation.* We construct v_n ∈ 1 + IC for n ≥ 1, with v_1 = 1, such that

  u·p₁(v_n) ≡ p₀(v_n) modulo JⁿD and v_{n+1} ≡ v_n modulo JⁿC.

For n = 1 this holds because u ∈ 1 + ID and I ⊆ J. Let v_n be given. The elements of 1 + IC and 1 + ID are units. So u·p₁(v_n)p₀(v_n)^{-1} = 1 + x with x ∈ ID ∩ JⁿD. It is again a cocycle, so

  p₀₂(x) = p₀₁(x) + p₁₂(x) + p₀₁(x)p₁₂(x),

and the last term is in J^{2n}D′ ⊆ J^{n+1}D′. So x is an additive cocycle for B_{n+1} → C_{n+1}, which is faithfully flat, and D_{n+1}, D′_{n+1} are the tensor products by 5.3(b). By the first step for the images of I and Jⁿ in B_{n+1} there is y ∈ IC ∩ JⁿC with p₀(y) − p₁(y) ≡ x modulo J^{n+1}D. Let v_{n+1} = v_n(1 + y). Then

  u·p₁(v_{n+1})p₀(v_{n+1})^{-1} = (1 + x)(1 + p₁(y))(1 + p₀(y))^{-1} ≡ 1 modulo J^{n+1}D,

because products of two of the elements x, p₀(y), p₁(y) are in J^{2n}D.

*Limit.* As C is J-adically complete, the v_n have a limit v, and u·p₁(v) = p₀(v), because D is separated. The ideal IC is closed, because C/IC is separated for J, which has the topology of p there (B1). So v ∈ 1 + IC. ∎

*Remarks.*

1. The statement and the proof have nothing to do with étale maps. They hold for all covers of bounded prisms. It is the vanishing of the first cohomology of 1 + I on objects. The proof does not use that I is invertible. [K1, 3.8] uses instead the lifting along the nilpotent immersions A/(p^m, Iⁿ) → A/(p^m, I) from [B, p. 3], and then passes to the limit.
2. For 𝒪^× in place of 1 + I this is wrong: there are line bundles. See test 2.

### Log structures

In 8.4 and 8.5 (𝔼, 𝒪_𝔼) is a category E(A, I) with one of the two sheaves of rings 𝒪 and 𝒪̄. The statements hold for every site with a sheaf of rings.

**8.4 ✔ (definitions; [Ka, 1.1, 1.2]).** A *prelog structure* on (𝔼, 𝒪_𝔼) is a presheaf of monoids 𝓟 with a homomorphism α: 𝓟 → (𝒪_𝔼, ·). A *log structure* is a prelog structure (𝓜, α) such that 𝓜 is a sheaf and α^{-1}(𝒪_𝔼^×) → 𝒪_𝔼^× is an isomorphism. This means that (𝒪_𝔼(B), 𝓜(B)) is a log ring in the sense of 1.1 for every B. For 𝒪_𝔼 = 𝒪, a δ_log-structure on (𝓟, α) is a δ_log-structure on every (B, 𝓟(B)) such that all maps are compatible with δ_log.

A log structure is *integral* if all 𝓜(B) are integral. The *trivial* log structure is 𝒪_𝔼^×.

**8.5 ✔ (the associated log structure).** Let (𝓟, α) be a prelog structure on (𝔼, 𝒪_𝔼). Let 𝓟^a be the sheaf associated with the presheaf N: B ↦ 𝓟(B)^a of 1.2.

(a) 𝓟^a is a log structure. If all 𝓟(B) are integral, so is 𝓟^a.

(b) Let g: (A, I) → (A′, I′) be a map of bounded prisms and 𝓛 a log structure on E(A′, I′), for 𝒪 or 𝒪̄ in both cases. Every homomorphism 𝓟 → g_*𝓛 over 𝒪_𝔼 → g_*𝒪_{𝔼′} extends to exactly one homomorphism 𝓟^a → g_*𝓛 over the same map.

(c) For 𝒪_𝔼 = 𝒪 every δ_log-structure on 𝓟 extends to exactly one on 𝓟^a. If the map in (b) is compatible with δ_log, so is its extension.

(d) If 𝓟 → 𝓠 is a map of prelog structures such that every B has a covering family B → C_i for which 𝓟(C)^a → 𝓠(C)^a is bijective for all C under one of the C_i, then 𝓟^a → 𝓠^a is an isomorphism.

*Proof.* (a) α extends to N by 1.2(b) and to N^#, since 𝒪_𝔼 is a sheaf. Let r ∈ 𝒪_𝔼(B)^×. The element [1, r] of N(B) gives a section of N^# with image r. Let x be a section over B with image r. Locally x comes from an element of N(C) with unit image, so it is [1, r] there by (U). So x = [1, r]. The product of a sheaf of monoids is computed locally, so N^# is integral if all N(B) are, and these are by 1.2(e).

(b) 𝓛(g^*B) is a log ring for every B. So 1.2(c) gives exactly one map N → g_*𝓛, and it factors uniquely through N^#, since g_*𝓛 is a sheaf.

(c) Let R(𝒪) be the functor B ↦ R(B) = {(a, d) ∈ B × B : a^p d = δ(a)} of 1.5. It is a sheaf, as it is given by equations in 𝒪 × 𝒪. By 1.5(c) it is a log structure. By 1.5(b) a δ_log-structure on 𝓟 is a homomorphism 𝓟 → R(𝒪) over 𝒪. So the first statement is (b) for 𝓛 = R(𝒪) and g = id. For the second one, the two maps from 𝓟^a to g_*R(𝒪) over 𝒪 → g_*𝒪 agree on 𝓟, so they are equal by (b).

(d) By assumption the map of presheaves 𝓟(B)^a → 𝓠(B)^a is bijective after passing to a covering family of B. So the composite 𝓟(B)^a → 𝓠(B)^a → 𝓠^a(B) satisfies (L1) and (L2), and 𝓠^a is the sheaf associated with 𝓟(B)^a. ∎

This is [K1, 2.14, 2.15] and [IV, §8.5] for Spf A. The proof of (c) needs no computation with δ_log, as in 1.6.

**8.6 ✔ (restriction to A/I).** Let (𝓜, α) be an integral log structure on (E(A, I), 𝒪). Then 𝒰 ⊆ 𝒪^× ⊆ 𝓜 acts on 𝓜. Let 𝓜̄(B) = 𝓜(B)/(1 + IB), with ᾱ: 𝓜̄(B) → B/IB.

(a) 𝓜̄ is a sheaf, and (𝓜̄, ᾱ) is an integral log structure on (E(A, I), 𝒪̄).

(b) 𝓜(B) → 𝓜̄(B) is surjective for every B, and 1 + IB acts simply transitively on its fibres.

*Proof.* (b) is clear from the definition: as 𝓜(B) is integral, 1 + IB acts freely. The content is that 𝓜̄ is a sheaf.

*Finite products.* 𝓜(∏ C_i) = ∏ 𝓜(C_i) and 1 + ∏ IC_i = ∏ (1 + IC_i). So 𝓜̄(∏ C_i) = ∏ 𝓜̄(C_i).

*Covers.* Let B → C be a cover and D = C ⊔_B C. Let m, m′ ∈ 𝓜(B) have the same image in 𝓜̄(C), so m′ = vm in 𝓜(C) with v ∈ 1 + IC. Then p₀(v)m = m′ = p₁(v)m in 𝓜(D), so p₀(v) = p₁(v), as the action is free. As 𝒰 is a sheaf, v ∈ 1 + IB, and m′ = vm in 𝓜(B), because 𝓜 is a sheaf. So 𝓜̄(B) → 𝓜̄(C) is injective.

Now let m ∈ 𝓜(C) be an element whose class has the same image under p₀ and p₁. Then p₀(m) = u·p₁(m) with exactly one u ∈ 1 + ID. By uniqueness p₀₂(u) = p₀₁(u)p₁₂(u). By 8.3 u = p₀(v)p₁(v)^{-1} with v ∈ 1 + IC. So p₀(v^{-1}m) = p₁(v^{-1}m), and v^{-1}m comes from 𝓜(B).

By 6.10(a), whose proof does not use δ_log, (B/IB, 𝓜̄(B)) is a log ring and 𝓜̄(B) is integral. ∎

*Remark.* The étale sites of Spf A and Spf(A/I) are the same by 8.1, and 𝓜̄ is the restriction of the log structure to Spf(A/I): it is the log structure associated with 𝓜 → 𝒪 → 𝒪̄, because by 1.2(a) the associated log ring of 𝓜(B) → B/IB is the pushout of 𝓜(B) ← B^× → (B/IB)^×, which is 𝓜(B)/(1 + IB). The point of (a) is that no associated sheaf has to be taken. By (b) sections of 𝓜̄ over every B lift to 𝓜. This is [K1, 3.8] and the first part of [DLMS, 2.1].

### Log prisms with a chart

**8.7 ✔ (definition).** Let θ: P → R be a homomorphism from an integral monoid to the multiplicative monoid of a ring. An object of 𝒞^sh(R, P) is X = (A, I, 𝓜, ρ, σ), where

- (A, I) is a bounded prism and ρ: R → A/I a ring map;
- 𝓜 is an integral log structure on (E(A, I), 𝒪) with a δ_log-structure;
- σ: P → 𝓜̄(A) is a homomorphism with ᾱ∘σ = ρ∘θ that is a *chart* of 𝓜̄: the map P^a → 𝓜̄ of log structures on (E(A, I), 𝒪̄) is an isomorphism. Here P stands for the constant presheaf with P → A/I → B/IB.

A map X → X′ is a pair of a map g: (A, I, ρ) → (A′, I′, ρ′) in 𝒫(R) and a homomorphism h: 𝓜 → g_*𝓜′ over 𝒪 → g_*𝒪 that is compatible with δ_log and with σ and σ′. Let U: 𝒞^sh(R, P) → 𝒫(R) be the functor (A, I, 𝓜, ρ, σ) ↦ (A, I, ρ).

A homomorphism h over 𝒪 → g_*𝒪 sends 1 + IB to 1 + I′g^*B, so it induces 𝓜̄ → g_*𝓜̄′, and the last condition makes sense. In the language of log formal schemes, σ is a strict map from (Spf(A/I), 𝓜̄) to Spf R with the log structure of P, see 8.10.

**8.8 ✔ (theorem).** For X in 𝒞^sh(R, P) let

  G(X) = (A, I, 𝓜(A) ×_{𝓜̄(A)} P, ρ, pr₂), with α(m, q) = α(m) and δ_log(m, q) = δ_log(m).

This is an equivalence G: 𝒞^sh(R, P) → 𝒞(R, P), and it commutes with the functors to 𝒫(R). An inverse sends (A, I, M, ρ, π) to the log structure associated with the constant presheaf M with M → A → B.

*Proof.* *G(X) is in 𝒞(R, P).* If m̄ = σ(q), then α(m) mod I = ᾱ(σ(q)) = ρ(θ(q)). (T1) holds by 8.6(b). The kernel of pr₂ is 1 + I ⊆ 𝓜(A), which is (T2), and (T3) is 8.6(b) again. A map (g, h) induces (m, q) ↦ (h(m), q).

*Notation.* For homomorphisms M → A and P → A/I and B in E(A, I) let M_B^a and P_B^a be the log rings associated with M → A → B and P → A/I → B/IB. A homomorphism ψ: M → 𝓜(A) over A is a *chart* of 𝓜 if the induced map from the log structure associated with B ↦ M_B^a to 𝓜 is an isomorphism, that is, if the maps M_B^a → 𝓜(B) satisfy (L1) and (L2). The same applies to σ: P → 𝓜̄(A).

*Step 1: lifting charts.* Let 𝓜 be an integral log structure on (E(A, I), 𝒪), let M → A and π: M → P satisfy (T1) to (T3) for P → A/I, and let ψ: M → 𝓜(A) and σ: P → 𝓜̄(A) be homomorphisms over A and A/I such that σ(π(m)) is the class of ψ(m). We show: ψ is a chart of 𝓜 if and only if σ is a chart of 𝓜̄.

The map π induces maps M_B^a → P_B^a, which are compatible with 𝓜(B) → 𝓜̄(B). They are surjective, since units lift from B/IB to B. Moreover

(∗) an element of M_B^a is determined by its images in P_B^a and in 𝓜(B).

Let [m, u] and [n, v] have the same images. By 1.2 there are s, t ∈ P with unit images in B/IB and π(m)s = π(n)t. Let s₀, t₀ ∈ M be lifts of s and t. By (T3) we can choose s₀ such that ms₀ = nt₀. As IB is in the Jacobson radical, s₀ and t₀ have unit images in B. So [n, v] = [1, w][m, u] for a unit w of B. Since 𝓜(B) is integral and the images in 𝓜(B) are equal, w = 1.

*Let σ be a chart.* (L1): if x, y ∈ M_B^a have the same image in 𝓜(B), their images in P_B^a have the same image in 𝓜̄(B). So these agree on a covering family of B, and by (∗) x and y do. (L2): let s ∈ 𝓜(B). On a covering family the class of s comes from P_C^a, so from some x ∈ M_C^a. By 8.6(b) s is the product of the image of x and an element v ∈ 1 + IC, which is the image of [1, v].

*Let ψ be a chart.* (L1): let x, y ∈ P_B^a have the same image in 𝓜̄(B). Choose preimages x′, y′ ∈ M_B^a. Their images in 𝓜(B) differ by an element v ∈ 1 + IB. If we replace x′ by [1, v]x′, which has the same image in P_B^a, the images in 𝓜(B) are equal. So x′ and y′ agree on a covering family, and x and y do. (L2): a section of 𝓜̄(B) lifts to 𝓜(B) by 8.6(b), and the lift comes from M_C^a on a covering family.

*Step 2: G is essentially surjective.* Let Y = (A, I, M, ρ, π) be in 𝒞(R, P). Let 𝓜 be the log structure associated with the constant presheaf M, with the δ_log of 8.5(c). It is integral by 6.2(c) and 8.5(a). By (T3) M → 𝓜(A) → 𝓜̄(A) induces a homomorphism σ: P → 𝓜̄(A) over A/I. It is a chart by step 1. So X = (A, I, 𝓜, ρ, σ) is in 𝒞^sh(R, P). The map M → 𝓜(A) ×_{𝓜̄(A)} P, m ↦ (m, π(m)), is a homomorphism over A and P, and it is compatible with δ_log. It is bijective by 6.2(a). So Y ≅ G(X).

*Step 3: the lifts of the chart are a chart.* Let X be in 𝒞^sh(R, P) and M = 𝓜(A) ×_{𝓜̄(A)} P. By step 1 the projection pr₁: M → 𝓜(A) is a chart of 𝓜. So by 8.5(b), for every map g: (A, I) → (A′, I′) and every log structure 𝓛 on E(A′, I′), the homomorphisms 𝓜 → g_*𝓛 over 𝒪 → g_*𝒪 correspond to the homomorphisms M → 𝓛(A′) over A → A′.

*Step 4: G is fully faithful.* Let X, X′ be in 𝒞^sh(R, P), with M and M′ as in step 3, and let (g, h): G(X) → G(X′) be a map. By step 3 there is exactly one h̃: 𝓜 → g_*𝓜′ over 𝒪 with h̃∘pr₁ = pr₁∘h on M. It is compatible with δ_log by 8.5(c), because h is. It is compatible with σ and σ′: for q ∈ P choose m ∈ M over q; then h̃(pr₁(m)) = pr₁(h(m)) lies over σ′(q). So (g, h̃) is a map with G(g, h̃) = (g, h), and by the uniqueness of h̃ it is the only one. ∎

*Remark.* The monoid M_B of the base change of 6.3 is generated by the images of M and of 1 + IB. So B ↦ M_B and the constant presheaf M have the same associated log structure.

This is the sheaf version of 6.10. The log ring M^a is replaced by the log structure associated with M. There is a map from M^a to its sections over A, but it is not surjective in general (test 1).

**8.9 ✔ (inverse images; all maps are strict).** Let g: (A, I) → (A′, I′) be a map of bounded prisms and 𝓜 a log structure on E(A, I). An *inverse image* of 𝓜 is a log structure g^*𝓜 on E(A′, I′) with a map 𝓜 → g_*g^*𝓜 over 𝒪 → g_*𝒪 such that every map 𝓜 → g_*𝓛 over 𝒪 → g_*𝒪, with 𝓛 a log structure on E(A′, I′), factors through exactly one map g^*𝓜 → 𝓛 over 𝒪. A map (g, h: 𝓜 → g_*𝓜′) is *strict* if it makes 𝓜′ an inverse image of 𝓜.

(a) Let 𝓜 be the log structure associated with a constant presheaf N → A, and 𝓜′ the one associated with N′ → A′. Let j: N → N′ be a homomorphism over A → A′ that is strict, that is, it induces an isomorphism from the log ring of N → A′ to the log ring of N′ → A′. Then the map 𝓜 → g_*𝓜′ given by j makes 𝓜′ an inverse image of 𝓜. In particular the log structure associated with N → A → A′ is an inverse image of 𝓜, so every object of 𝒞^sh(R, P) has inverse images along all g.

(b) All maps in 𝒞^sh(R, P) are strict.

*Proof.* (a) Let 𝓛 be a log structure on E(A′, I′). By 8.5(b) the maps 𝓜 → g_*𝓛 over 𝒪 → g_*𝒪 are the homomorphisms N → 𝓛(A′) over A → A′, and the maps 𝓜′ → 𝓛 over 𝒪 are the homomorphisms N′ → 𝓛(A′) over A′. As 𝓛(A′) with its map to A′ is a log ring, these are by 1.2(c) the homomorphisms from the log rings of N → A′ and N′ → A′ to it. These log rings are isomorphic by j. The last statement is the case j = id, with 8.8, step 3.

(b) Let X → X′ be a map over g. By 8.8, step 3, 𝓜 and 𝓜′ are associated with M = G(X) and M′ = G(X′), and the map 𝓜 → g_*𝓜′ is given by M → M′. This is strict by 6.4(c). So (b) follows from (a). ∎

**8.10 (the site, crystals, and the literature; (a) ✔).** (a) Let the covers in 𝒞^sh(R, P) be the maps whose image in 𝒫(R) is a cover. Then G preserves and reflects covering families, pushouts along flat maps and finite products. So 6.6 holds for 𝒞^sh(R, P), and crystals of modules, vector bundles and F-crystals on 𝒞^sh(R, P) and 𝒞(R, P) are the same. So the results 7.6, 7.7 and 7.10 carry over to 𝒞^sh(R, P) under the assumptions on P that are made there, and the examples 7.9 are examples for 𝒞^sh(R, P).

(b) Let R be p-adically complete with bounded p-power torsion, let P be fine and saturated, and let M_X be the log structure on X = Spf R associated with P → R. Then the opposite of 𝒞^sh(R, P) is the strict site (X, M_X)^str of [DLMS, 2.3].

*Proof.* (a) U determines the notions on both sides by 6.6, and G is an equivalence that commutes with U. The restriction of modules over 𝒪 along an equivalence of categories is an equivalence, and it preserves crystals, vector bundles and Frobenius structures. No covers are needed for this.

(b) We compare the definitions.

- *The sheaves.* By 8.1(c) E(A, I) is the category of affine formal schemes that are étale over Spf A. Every étale formal scheme over Spf A has a covering by these, and a covering of an affine one has a finite refinement by affine ones. So restriction to E(A, I) is an equivalence on sheaves. The same holds for A/I and 𝒪̄, with the same category E(A, I).
- *Log prisms.* In [K1, 3.3] a log prism is a bounded prism with a log structure on Spf A and a δ_log-structure that come from a prelog prism (A, I, M). By 8.8 this is the case for all objects of 𝒞^sh(R, P), with M = G(X).
- *Maps to X.* As A/I is p-adically complete, a map Spf(A/I) → X is a ring map ρ: R → A/I. The inverse image of M_X under it is the log structure P^a on (E(A, I), 𝒪̄): both have the same maps to log structures, namely the homomorphisms from P over R → A/I. So a strict map (Spf(A/I), 𝓜̄) → (X, M_X) over ρ is a chart σ: P → 𝓜̄(A) with ᾱ∘σ = ρ∘θ.
- *Saturation.* [DLMS] assume that 𝓜 is saturated. This holds automatically: P_B^a is saturated if P is, and so is 𝓜̄ ≅ P^a. If x ∈ 𝓜(B)^gp and xⁿ ∈ 𝓜(B) for some n ≥ 1, the image x̄ of x in 𝓜̄(B)^gp lies in 𝓜̄(B). The kernel of 𝓜(B)^gp → 𝓜̄(B)^gp is 1 + IB, so x ∈ 𝓜(B).
- *The remaining conditions.* In [DLMS] the map to (X, M_X) has to have a saturated chart étale locally, which is the case, since P is a chart of both sides. Covers have to be strict, which is automatic by 8.9(b). Maps agree by definition. ∎

So the results of section 7 are results on the strict log prismatic site of the literature, for log formal schemes Spf R with a chart. In Lean 8.10(b) is not stated separately: 11.14 is proved there, for every p-adic formal scheme X.

*Remark (integral instead of fs).* [IV, §8.20] also has the variant with integral log structures. For P integral, 𝒞^sh(R, P) is its strict part, by the same proof.

**8.11 ✔ (theorem: étale local independence of the chart).** Let f: P → Q be a homomorphism of integral monoids over R. Assume that there are étale R-algebras R_1, …, R_n such that R → ∏ R_i is faithfully flat and f induces isomorphisms of log rings (P, R_i)^a → (Q, R_i)^a for all i. Then f^*: 𝒞(R, Q) → 𝒞(R, P) is an equivalence of categories that commutes with U.

*Proof.* *Step 0: strictness modulo the radical.* Let C → C̄ be a surjective ring map whose kernel is in the Jacobson radical, and let P → Q → C be homomorphisms, with Q integral. If (P, C̄)^a → (Q, C̄)^a is bijective, so is (P, C)^a → (Q, C)^a. First, as in the proof of (∗) in 8.8, two elements of (P, C)^a with the same image in (P, C̄)^a differ by a unit w of C, and the same holds for Q. *Injective:* let x, y ∈ (P, C)^a have the same image z in (Q, C)^a. Then they have the same image in (P, C̄)^a, so y = wx, and z = wz. As (Q, C)^a is integral, w = 1. *Surjective:* let y ∈ (Q, C)^a. As units lift along C → C̄, there is x ∈ (P, C)^a such that the image of x in (Q, C)^a and y have the same image in (Q, C̄)^a. So y is the image of wx for some unit w.

*Step 1.* Let (A, I, ρ) be in 𝒫(R). We show that f induces an isomorphism P^a → Q^a of log structures on (E(A, I), 𝒪̄). By 8.1(c) there are B_i in E(A, I) with B_{i,1} = A_1 ⊗_R R_i, and A → B_i is a covering family. For every B in E(A, I) the family B → B ⊔_A B_i is covering. If C is an object under B_i, the ring map R → C_1 factors through R_i, so (P, C_1)^a → (Q, C_1)^a is bijective by 1.4. By step 0 for C/IC → C_1 the map (P, C/IC)^a → (Q, C/IC)^a is bijective. The claim is 8.5(d).

*Step 2.* Let f^♯: 𝒞^sh(R, Q) → 𝒞^sh(R, P) be σ ↦ σ∘f. By step 1 σ∘f is a chart if σ is. By 8.5(b) the homomorphisms Q → 𝓜̄(A) over R → A/I are the maps Q^a → 𝓜̄, and by step 1 these are the maps P^a → 𝓜̄, that is the homomorphisms P → 𝓜̄(A). So for given (A, I, 𝓜, ρ) the map σ ↦ σ∘f is a bijection on charts, and by the same argument for 𝓜̄′(A′) a map is compatible with σ and σ′ if and only if it is with σ∘f and σ′∘f. So f^♯ is an isomorphism of categories.

*Step 3.* We have 𝓜(A) ×_{𝓜̄(A)} P = (𝓜(A) ×_{𝓜̄(A)} Q) ×_Q P, so G∘f^♯ ≅ f^*∘G. By 8.8 both G are equivalences, so f^* is one. ∎

*Remarks.*

1. 6.11 is the case n = 1, R_1 = R. The same proof works for a map of charts (R, P) → (R′, Q) with R ≅ R′, and this is the form in Lean.
2. *An example that is not covered by 6.11.* Let R = R′ × R″, x′ ∈ R′ and x″ ∈ R″ not units, P = ℕ with 1 ↦ (x′, x″), and Q = ℕ² with e₁ ↦ (x′, 1) and e₂ ↦ (1, x″). Let f(1) = e₁ + e₂. Over R′ the image of e₂ is 1, so both log rings are ℕ × R′^× by 1.3, and similarly over R″. Over R the log rings are ℕ × R^× and ℕ² × R^×, and f does not induce an isomorphism. By 8.11 f^* is an equivalence. The reason is that the ring of an object of 𝒞(R, P) is a product A′ × A″, and to give a lift (t′, t″) of the image of (x′, x″) is the same as to give the lifts (t′, 1) and (1, t″).
3. For stage 7 one needs a category that depends only on the log structure of Spf R, and descent along étale covers of R. By 8.11, or directly by 8.10(b), 𝒞^sh(R, P) is such a category if there is a global chart. Section 9 treats the general case.

**8.12 ✔ (trivial log structures).** If θ(P) ⊆ R^×, then 𝓜 = 𝒪^× for every X in 𝒞^sh(R, P), and U: 𝒞^sh(R, P) → 𝒫(R) is an equivalence. This holds in particular for P = {1}.

*Proof.* All values of P → B/IB are units, so P^a = 𝒪̄^× by 1.2(b). So every section of 𝓜̄ has a unit as image in 𝒪̄, and every section of 𝓜 has a unit as image in 𝒪, since IB is in the Jacobson radical. As 𝓜 is a log structure, 𝓜 = 𝒪^×. Its δ_log is δ(u)u^{-p}. Conversely 𝒪^× with this δ_log and P → 𝒪̄(A)^× is an object. The homomorphisms h: 𝒪^× → g_*𝒪^× over 𝒪 → g_*𝒪 are unique, and they are compatible with δ_log and σ. ∎

This agrees with 6.7: for trivial log structures the theory is the one without log structures.

### Tests and Lean files

**8.13 ✔ (tests).**

1. *M^a is not enough.* Let A = A′ × A″ be a product of non-zero prisms, P = ℕ and M = ℕ × (1 + I) with a lift t = (t′, t″) of the chart such that t′ and t″ are not units, for example t = 0 and δ_log(1) = 0. Then M_A^a = ℕ × A^× by 1.3 and 1.7. The log structure has 𝓜(A) = 𝓜(A′) × 𝓜(A″) ⊇ (ℕ × A′^×) × (ℕ × A″^×), where the exponents on the two factors are independent. So B ↦ M_B^a is not a sheaf, and the associated sheaf in 8.5 is needed. Still 𝓜(A) ×_{𝓜̄(A)} P = M, since P is the diagonal in 𝓜̄(A).
2. *Units do not lift like 1 + I.* Let ℒ be a line bundle on A, and let 𝓜(B) be the set of pairs of a locally constant function n: Spec B → ℕ and a generator s of ℒ^{⊗n} ⊗ B, with the product (n, s)(n′, s′) = (n + n′, s ⊗ s′), and with α(n, s) = s where n = 0 and α(n, s) = 0 where n > 0. This is an integral log structure, with 𝓜/𝒪^× = ℕ (locally constant functions). A lift of 1 ∈ ℕ to 𝓜(A) is a generator of ℒ. So for non-trivial ℒ the statement of 8.6(b) is wrong for 𝒪^× in place of 1 + I. Moreover 𝓜 is not associated with any homomorphism M → A from a monoid, although it is on an étale cover of A: otherwise there would be elements of M of degree 1 near every point, so ℒ would be trivial on the parts of a finite decomposition of Spec A into open and closed subsets, and hence trivial. In [K1, 3.3] such log structures are excluded by definition.
3. *Integrality is needed* for 8.6. In test 5 of 6.12 the group 1 + I does not act freely on M^a.
4. *The log point.* For R = 𝔽_p, P = ℕ, θ(1) = 0 and the prism (ℤ_p, (p)), the log structure is ℕ × B^× on connected B, with α(n, u) = 0ⁿu, and δ_log(1, 1) = d is an arbitrary element of ℤ_p. All d give isomorphic objects, by test 2 of 6.12. In 𝒞^sh the isomorphism is the identity on 𝒪^× and sends (1, 1) to (1, v) with v ∈ 1 + pℤ_p.
5. *The chart condition is needed.* If σ is only a homomorphism with ᾱ∘σ = ρ∘θ, then for P = {1} every integral log structure with δ_log would be allowed, for example the one in test 4, and 𝒞^sh(R, {1}) would not be 𝒫(R).
6. *Zero ring.* E(A, I) contains the zero prism, and 𝓜(0) = {∗} for every log structure, both by the sheaf condition and because (0, 𝓜(0)) is a log ring.

In Lean, test 1 says that B ↦ M_B^a is not a sheaf for the zero chart ℕ → A, 1 ↦ 0, over any non-zero prism. In test 5 the log structure is that of an object over the zero chart of R. The example in remark 2 of 8.11 is proved for all finite products of rings. Further examples: if W(k) → W(K) is étale for perfect fields k ⊆ K, then K is finite over k; the structure sheaf with the identity is a log structure; a map from the trivial log structure to one with a section that is not a unit does not give an inverse image. Test 2 and the isomorphisms in test 4 are on paper only. Test 3 is a statement about 6.12.

**8.14 (Lean files).** Paths are relative to `LogPrismatic/LogPrismatic/`. All files are in the state "proved, not offered".

| File | Content | Roadmap of Tau Ceti |
|---|---|---|
| `Flat/Cocycle.lean` | the first step of 8.3; no prisms | Tau Ceti has it without ideals (`Amitsur`) |
| `DeltaRing/EtaleCompletion.lean` | 8.1(b) and the δ-structure in 8.1(c), for δ-rings; no prisms | [I], §0.28 |
| `Prismatic/UnitTorsor.lean` | 8.3 | [IV], §8.12 |
| `Category/AssociatedSheaf.lean` | sheaves of monoids for the topology of 5.5, associated sheaves, (L1) and (L2) | none (general theory of sites) |
| `Prismatic/Etale/{Basic,Reduction}.lean` | étale maps of bounded prisms, E(A, I); 8.1, 8.2(a), (b) | [I], §0.28; [IV], §8.0a |
| `Etale/HomOver.lean` | 8.2(c), and homomorphisms F → g_*F′ | [IV], §8.0a |
| `Etale/LogStructure.lean` | 8.4, 8.5(a), (b), and charts | [IV], §8.5 |
| `Prismatic/Etale/DeltaLog.lean` | 8.5(c) | [IV], §§8.4, 8.5 |
| `Prismatic/Etale/LogReduction.lean` | 8.6 | [IV], §§8.5, 8.20 |
| `Prismatic/Etale/ChartLift.lean` | step 1 of 8.8 | [IV], §8.20 |
| `Etale/InverseImage.lean` | 8.9(a) | [IV], §8.5 |
| `Etale/ChangeOfChart.lean` | 8.5(d), and step 2 of 8.11 for one prism | none |
| `Prismatic/Log/{SheafLogPrism,SheafEquivalence}.lean` | 8.7 and 8.8 | [IV], §§8.5, 8.20 |
| `Prismatic/Log/SheafStrict.lean` | 8.9(b) | [IV], §8.20 |
| `Crystal/Equivalence.lean` | crystals and an equivalence of categories; no prisms | [III], §7.5 |
| `Prismatic/Log/SheafSite.lean` | 8.10(a), 8.12 | [IV], §8.20; [III], §7.5 |
| `Log/LocalStrict.lean` | step 0 of 8.11; no prisms | CrystallineCohomology, CR.5:log-algebra.1 |
| `Prismatic/Log/{SheafChangeOfChart,EtaleStrict}.lean` | 8.11 | none |
| `Examples/LogStructure.lean` | 8.13 | |

| Statement | Lean |
|---|---|
| 8.1 | `BoundedPrismCat.isEtale`, `EtalePrism`; (a) `BoundedPrismCat.isEtale_of_isPushout`, `BoundedPrismCat.isEtale_lift`, `BoundedPrismCat.isEtale_of_postcomp`; (b) `BoundedPrismCat.existsUnique_hom_of_isEtale`; (c) `BoundedPrismCat.exists_isEtale`, `EtalePrism.isEquivalence_reduction`; for δ-rings `IsAdicallyEtale`, `IsAdicallyEtale.isDeltaMap`, `IsAdicallyEtale.exists_deltaRing` |
| 8.2 | (a) `IsEtaleSheaf`, with instances for 𝒪 and 𝒪̄, and `PrelogStructure.IsLogStructure.exists_glue_one_add` for 𝒰; (b) an instance of `EssentiallySmall`, `IsMonoidSheaf`, `IsLocallyBijective`, `exists_isLocallyBijective`; (c) `EtaleGeometry.exists_isPushout_ofBase`, `EtaleGeometry.exists_isCovering_over` |
| 8.3 | `Amitsur.exists_eq_sub`, `BoundedPrismCat.exists_eq_mul_of_cocycle` |
| 8.4 | `PrelogStructure`, `PrelogStructure.IsLogStructure`, `PrelogStructure.DeltaLog`; maps over g: `EtaleGeometry.HomOver`, `PrelogStructure.IsOver` |
| 8.5 | `PrelogStructure.IsAssociated`; (a) `PrelogStructure.exists_isAssociated`, `PrelogStructure.IsAssociated.isCancelMul`; (b) `PrelogStructure.IsAssociated.existsUnique_extend`; (c) `PrelogStructure.IsAssociated.existsUnique_deltaLog`, `PrelogStructure.IsAssociated.isCompatible`; (d) `IsLocallyBijective.comp`, `IsLocallyBijective.of_comp` |
| 8.6 | `PrelogStructure.reduction`; (a) `PrelogStructure.IsLogStructure.reduction`; (b) `PrelogStructure.toReduction_surjective`, `PrelogStructure.IsLogStructure.exists_eq_mul` |
| 8.7 | `SheafLogPrism`, `PrelogStructure.IsChart`, `SheafLogPrism.toPrismsOver` |
| 8.8 | the functor `SheafLogPrism.toCharted` and an instance of `IsEquivalence`; step 1 `PrelogStructure.IsChart.lift`, `PrelogStructure.IsChart.reduction`; step 3 `SheafLogPrism.isChart_lifts`, `SheafLogPrism.existsUnique_homOver` |
| 8.9 | `PrelogStructure.IsInverseImage`; (a) `PrelogStructure.IsAssociated.isInverseImage`, `PrelogStructure.IsAssociated.exists_isInverseImage`, `SheafLogPrism.exists_isInverseImage`; (b) `SheafLogPrism.isInverseImage_log` |
| 8.10(a) | instances of `HasFlatPushouts`, `HasFiniteProducts`, `PreservesFiniteProducts` and `HasEpiProjections`, which give the topology `flatTopology (SheafLogPrism.toPrism p θ)`; `SheafLogPrism.isEquivalence_restrict_crystal`, `SheafLogPrism.isEquivalence_restrict_vectorBundle`, `SheafLogPrism.isEquivalence_restrict_fCrystal` |
| 8.11 | `ChartedLogPrism.isEquivalence_restrict_of_etale`; step 0 `Logification.bijective_map_of_surjective`; step 1 `IsLocallyStrict`, `isLocallyStrict_of_etale`; step 2 `SheafLogPrism.isEquivalence_restrict`; step 3 `SheafLogPrism.restrictIso`, `ChartedLogPrism.isEquivalence_restrict_of_isLocallyStrict` |
| 8.12 | `SheafLogPrism.isUnit`, `SheafLogPrism.isEquivalence_toPrismsOver` |

Here `PrelogStructure` stands for `EtaleGeometry.PrelogStructure`. The files in the folder `Etale/` are written for all étale sites, see 9.15.

Not formalized: 8.10(b) in the form stated here, see 11.14 for the general statement, which is in Lean; the remarks, except the example in 8.11; the parts of the tests named at the end of 8.13.

Differences between Lean and the text. None of them weakens a statement that is marked ✔.

- *Presheaves of monoids* are functors from E(A, I) to commutative monoids, without opposite categories. The sheaf condition is unique gluing over finite covering families (`CoveringFamilies.HasUniqueGluing`). A sheaf of rings is a functor on all bounded prisms whose restriction to every E(A, I) is a sheaf. So 𝒪 and 𝒪̄ are treated at the same time, and g_*𝒪 needs no definition.
- *Maps over g.* A homomorphism F → g_*F′ is a compatible family of homomorphisms F(B) → F′(B′), one for each map B → B′ over g. The value for B → g^*B determines the others, so this is the same. No choice of the pushouts g^*B is needed. So the functors g^* and g_* of 8.2(c) do not occur. What is proved is that pushouts of étale prisms and of covering families exist (8.2(c)) and that maps over g into a sheaf extend uniquely along F → F^# (`EtaleGeometry.HomOver.existsUnique_extend`).
- *8.1.* The δ-structure is constructed for every ring that is complete for an ideal, and étale over a δ-ring modulo all powers of it.
- *8.3.* The first version of the proof used the filtration of 1 + I by the groups 1 + IJⁿ and its graded pieces, and that I is invertible. The proof above is shorter.
- *8.8 and 8.9.* The first version of the proof used the presheaf B ↦ M_B of 6.3. With the constant presheaf no base change of log prisms is needed.
- *8.11.* The first version of the proof lifted R_i → C_1 to C/IC, which step 0 makes unnecessary.
- *8.12* follows in Lean from 6.7 and 8.8.

*Replacing parts of this section.* 8.8 uses the site only through 8.2, 8.3 and the pushouts in E(A, I). So any other category of prisms over (A, I) with these properties would do, for example the flat prisms over (A, I), up to questions of size. When Tau Ceti has the étale site of Spf A and log structures on it, only 8.1(c) and 8.2 have to be compared with it. Associated sheaves are used only through (L1), (L2) and the universal property; their existence is taken from Mathlib in one theorem, `exists_isLocallyBijective`. `Flat/Cocycle.lean`, `DeltaRing/EtaleCompletion.lean`, `Log/LocalStrict.lean` and `Crystal/Equivalence.lean` do not mention log prisms and can be offered on their own.

*What is left to stage 7.* Log structures on Spf R that have a chart only étale locally, and the log site for them. By 8.8 and 8.11 the results of section 7 apply on the members of an étale cover of R, and one needs descent of crystals along it. It also has to be decided whether objects as in test 2, without a global chart on A, are allowed. All of this is section 9.

## 9. The general log site

This is stage 7. So far the base has a chart P → R on all of Spf R. This section removes the chart. The base is Spf R with any log structure. Charts are assumed only where this is said. The results are:

- the log site is defined by the log structure alone (9.6). If there is a chart, it is the category of stages 4 to 6 (9.7), and for the trivial log structure it is the prismatic site of R;
- all maps are strict, and pushouts along flat maps and finite products exist, so the topology and the crystals of section 5 are available (9.8);
- crystals and F-crystals satisfy étale descent in R (9.9);
- if each piece R_i of an étale cover of R has a framed object S_i, crystals and F-crystals on the whole site are modules over the rings of the S_i with descent data (9.11). The charts and coordinates of the pieces need not be related to each other. This contains the semistable case;
- it makes no difference for crystals whether log structures without a chart on all of A are allowed (9.10). This was left open in section 8.

*The idea* is one general theorem on crystals, 9.1. Étale descent, the independence of the class of objects, and the description by a covering object S are three special cases.

References: those at the beginning of the file and of sections 5 to 8.

**Notation.** As in section 8, J_A = (p) + I and A_n = A/J_Aⁿ. "Complete" for a ring R means that R is p-adically complete and separated. For complete rings S and T over R, S ⊗̂_R T is the p-adic completion of S ⊗_R T. It is complete, with (S ⊗̂_R T)/pⁿ = S/pⁿ ⊗_{R/pⁿ} T/pⁿ, because the ideal (p) is finitely generated.

### Descent of crystals along a functor

**9.1 ✔ (theorem).** Let 𝒞 be a category with a functor U to Prism^b and a class 𝒦 of maps with (C1) and (C2) of 5.7. Let F: 𝒞 → (Sets) be a functor such that

- (C3′) for every X there is a map X → C in 𝒦 with F(C) ≠ ∅.

Let 𝒞_F be the category of the pairs (X, x) with x ∈ F(X), and similarly 𝒞_{F×F} and 𝒞_{F×F×F}. The projections are functors q₀, q₁: 𝒞_{F×F} → 𝒞_F. A *descent datum* on a crystal 𝓕′ on 𝒞_F is an isomorphism ε: q₀^*𝓕′ ≅ q₁^*𝓕′, that is isomorphisms ε_{x,y}: 𝓕′(X, x) → 𝓕′(X, y) that are compatible with the maps of 𝒞_{F×F}, such that ε_{y,z}ε_{x,y} = ε_{x,z} for all x, y, z ∈ F(X).

Then restriction to 𝒞_F is an equivalence from crystals on 𝒞 to crystals on 𝒞_F with a descent datum. This holds for modules over X ↦ A_X/J_Xⁿ, for vector bundles over X ↦ A_X, and for F-crystals, where ε has to commute with Φ.

*Proof.* Let 𝒞° be the full subcategory of the X with F(X) ≠ ∅. If X is in 𝒞° and X → Y is a map, then Y is in 𝒞°.

*Step 1: from 𝒞° to 𝒞_F.* Here 𝒪 can be any functor to rings, and no covers are needed. Let (𝓕′, ε) be given. For X in 𝒞° let 𝓕(X) be the set of the families (m_x)_{x ∈ F(X)} with m_x ∈ 𝓕′(X, x) and ε_{x,y}(m_x) = m_y for all x, y. By the cocycle condition ε_{x,x} = id, and 𝓕(X) → 𝓕′(X, x) is bijective for every x. For f: X → Y and m = (m_x) ∈ 𝓕(X) choose x and put

  𝓕(f)(m)_y = ε_{f(x),y}(𝓕′(f)(m_x)) for y ∈ F(Y).

This is in 𝓕(Y), and it does not depend on x: for x′ ∈ F(X) we have 𝓕′(f)(m_{x′}) = 𝓕′(f)(ε_{x,x′}(m_x)) = ε_{f(x),f(x′)}(𝓕′(f)(m_x)), and the cocycle condition applies. So 𝓕 is a functor, and it is a crystal, because 𝓕(f) is identified with 𝓕′(f): 𝓕′(X, x) → 𝓕′(Y, f(x)). Its restriction to 𝒞_F is 𝓕′ with ε. A morphism 𝓕′ → 𝓖′ that commutes with ε acts on these families, and it is the only morphism 𝓕 → 𝓖 with the given restriction. So restriction is an equivalence from crystals on 𝒞° to crystals on 𝒞_F with a descent datum. If 𝓕′ is a vector bundle, so is 𝓕. For F-crystals apply the statement on morphisms to Φ and Φ^{-1}, over the rings L_X = A_X[1/I_X].

*Step 2: from 𝒞 to 𝒞°.* Restriction from 𝒞 to 𝒞° is an equivalence. This was shown in the proofs of 5.7(b), 5.9 and 5.11 for the category 𝒞° of the objects that receive a map from S. The proofs use only two properties of 𝒞°: it contains Y if it contains X and there is a map X → Y, and every X has a map to an object of 𝒞° in 𝒦. ∎

*Special cases.*

1. *A subcategory.* Let 𝒞° be a full subcategory with these two properties. Then restriction to 𝒞° is an equivalence for the three kinds of crystals. This is step 2, or the case where F(X) has one element for X in 𝒞° and none otherwise. The orientable objects in 7.7(d) are an example.
2. *A covering object.* Let F = Hom(S, −), and let S^(1) and S^(2) exist. Then id_S is an initial object of 𝒞_F, and the same holds for S^(1) and S^(2) in the other two categories. So crystals on them are modules, by 5.6. This gives 5.7(b), 5.9 and 5.11 again.
3. *A cover of the base.* This is 9.9.

### Log structures on Spf R

**9.2 ✔ (the étale site of Spf R).** Let R be a complete ring. Let E(R) be the category of the complete R-algebras S such that S/pⁿ is étale over R/pⁿ for all n. A finite family S → S_i in E(R) is *covering* if S/p → ∏ S_i/p is faithfully flat. Let 𝒪 be the functor S ↦ S.

(a) S ↦ S/p is an equivalence from E(R) to étale R/p-algebras. If S is in E(R) and T is a complete R-algebra, the maps S → T of R-algebras are the maps S/p → T/p of R/p-algebras. E(R) has finite products and the pushouts S′ ⊗̂_S S″, and it is essentially small.

(b) 𝒪 is a sheaf.

(c) A map f: R → R₁ of complete rings induces f^*: E(R) → E(R₁), S ↦ S ⊗̂_R R₁. It preserves covering families, finite products and pushouts.

(d) Let (A, I) be a bounded prism. Then A/I is complete, and B ↦ B/IB is an equivalence E(A, I) → E(A/I) that preserves and reflects covering families. It maps the sheaf 𝒪̄ of 8.2 to 𝒪.

*Proof.* (a) This is the proof of 8.1(b) and (c) for the ideal (p) of R, without the δ-structures. Pushouts and products are those of étale R/p-algebras.

(b) For a cover S → T the maps S/pⁿ → T/pⁿ are flat, and they are faithfully flat because p is nilpotent. So S/pⁿ → T/pⁿ ⇉ T/pⁿ ⊗_{S/pⁿ} T/pⁿ is an equalizer. Take the limit over n. For finite products the claim is clear.

(c) By (a) this can be checked for the base change of étale algebras along R/p → R₁/p.

(d) By (B1) the ring B/IB is complete for every B in E(A, I). As J_Aⁿ ⊆ (pⁿ) + I, the ring B/(IB + pⁿB) is a base change of B_n, so it is étale over A/(I + pⁿA). So B/IB is in E(A/I), with (B/IB)/p = B_1. By (a) and 8.1(c) both categories are equivalent to étale A_1-algebras, and covering families are defined in terms of these. ∎

If S is in E(R), then E(S) is the category of the objects of E(R) under S. For a bounded prism (A, I) with a map ρ: R → A/I and S in E(R), let A_S be the object of E(A, I) with A_S/IA_S = S ⊗̂_R A/I. For every bounded prism T over (A, I) the maps A_S → T over (A, I) are the maps S → T/IT of R-algebras, by 8.1(b) and (a). If R → S_i is a cover, so is A → A_{S_i}.

*Remark.* The assumption that R is complete is harmless. For any ring R a map from R to a complete ring factors uniquely through lim R/pⁿ. So 𝒫(R) = 𝒫(lim R/pⁿ).

**9.3 ✔ (log structures and inverse images).** In this subsection E is one of the sites E(R) with 𝒪, or E(A, I) with 𝒪 for a bounded prism, and f: E → E₁ comes from a map R → R₁ of complete rings, or from a map of bounded prisms. By 9.2(d) the log structures on (E(A, I), 𝒪̄) are the log structures on E(A/I). For T in E let E_T be the category of the objects of E under T.

The definitions and results 8.4 and 8.5 hold for E(R) with the same proofs. We call a log structure on (E(R), 𝒪) a log structure *on Spf R*. If 𝓛 is a log structure on E and 𝓝 one on E₁, a homomorphism h: 𝓛 → f_*𝓝 over 𝒪 → f_*𝒪 consists of homomorphisms 𝓛(S) → 𝓝(S₁), one for every S in E, S₁ in E₁ and map S → S₁ over f, that are compatible with all maps and with α. We say that h is *strict* if it makes 𝓝 an inverse image of 𝓛 as in 8.9. This means that every homomorphism 𝓛 → f_*𝓝′ over 𝒪 → f_*𝒪 factors through exactly one homomorphism 𝓝 → 𝓝′ over 𝒪.

(a) *Existence.* Every log structure 𝓛 on E has an inverse image f^*𝓛 on E₁.

(b) *Composition.* Let h: 𝓛 → f_*𝓛₁ be strict and f₁: E₁ → E₂ a second map. For every log structure 𝓝 on E₂ every homomorphism 𝓛 → (f₁f)_*𝓝 over 𝒪 → (f₁f)_*𝒪 factors through exactly one homomorphism 𝓛₁ → f₁_*𝓝 over 𝒪 → f₁_*𝒪. A homomorphism h₁: 𝓛₁ → f₁_*𝓛₂ is strict if and only if the composite 𝓛 → (f₁f)_*𝓛₂ is.

(c) *Charts.* Let T and T₁ be the initial objects of E and E₁. Let P → 𝓛(T) be a chart, that is a homomorphism from a monoid P such that 𝓛 is the log structure associated with the constant presheaf P. Then h: 𝓛 → f_*𝓝 is strict if and only if P → 𝓛(T) → 𝓝(T₁) is a chart of 𝓝.

(d) *Restriction.* Let h: 𝓛 → f_*𝓝 be strict and S → S₁ a map over f. Then the restriction of h to E_S and (E₁)_{S₁} is strict.

(e) *Strictness is local.* Let S_{1,i} be a covering family of the initial object of E₁, and S_i → S_{1,i} maps over f with S_i in E. If the restrictions of h to E_{S_i} and (E₁)_{S_{1,i}} are strict, then h is strict.

(f) *Integrality.* If 𝓛 is integral and h: 𝓛 → f_*𝓝 is strict, then 𝓝 is integral.

*Proof.* (a) For S₁ in E₁ let N(S₁) be the colimit of the monoids 𝓛(S) over all pairs of an object S of E and a map S → S₁ over f. The maps 𝓛(S) → S → S₁ make N a prelog structure on E₁. By definition the homomorphisms N → 𝓝 over 𝒪 are the homomorphisms 𝓛 → f_*𝓝 over 𝒪 → f_*𝒪. So the log structure associated with N has the universal property, by 8.5(b) for the identity.

(b) *A log structure on E₁.* Let f₁: E₁ → E₂ and let 𝓝 be a log structure on E₂. Let f₁^♭𝓝 be the fibre product of f₁_*𝓝 and 𝒪 over f₁_*𝒪. So its sections over S₁ are the pairs of a section n of f₁_*𝓝 and an element r ∈ S₁ with the same image in f₁_*𝒪. This is a sheaf, and with (n, r) ↦ r it is a log structure on E₁: if r is a unit, there is exactly one n with the same image as r, because the values of 𝓝 are log rings. The homomorphisms 𝓛₁ → f₁_*𝓝 over 𝒪 → f₁_*𝒪 are the homomorphisms 𝓛₁ → f₁^♭𝓝 over 𝒪. So if h: 𝓛 → f_*𝓛₁ is strict, then composition with h is a bijection

  Hom(𝓛₁, f₁_*𝓝) ≅ Hom(𝓛, (f₁f)_*𝓝),

where all homomorphisms are over the maps of the rings: by the definition of strictness for the target f₁^♭𝓝, both sides are the homomorphisms 𝓛 → f_*f₁^♭𝓝 over 𝒪 → f_*𝒪.

*The claim.* In

  Hom(𝓛₂, 𝓝) → Hom(𝓛₁, f₁_*𝓝) ≅ Hom(𝓛, (f₁f)_*𝓝)

the second map is bijective. So the first is bijective for all 𝓝 if and only if the composite is.

(c) By 8.5(b) the homomorphisms 𝓛 → f_*𝓝′ over 𝒪 → f_*𝒪 are the homomorphisms P → 𝓝′(T₁) over T → T₁. These are the homomorphisms P^a → 𝓝′, where P^a is the log structure on E₁ associated with P → T → T₁. So P^a is an inverse image of 𝓛, and h is strict if and only if P^a → 𝓝 is an isomorphism.

(d) *The restriction of 𝓛 to E_S is an inverse image.* Let T be the initial object of E and j: T → S the map. The objects of E_S are the objects of E under S. So a homomorphism from 𝓛 to a log structure 𝓝′ on E_S, over j, is the same as a homomorphism 𝓛|_S → 𝓝′ over 𝒪: a map from an object B of E to an object B′ of E_S factors through the object B ⊔ S of E_S, so the homomorphism is determined by its values on the objects of E_S. Hence 𝓛 → 𝓛|_S is strict. *The claim.* The composite 𝓛 → 𝓝 → 𝓝|_{S₁} of strict homomorphisms is strict by (b), and it is also the composite 𝓛 → 𝓛|_S → 𝓝|_{S₁}. As 𝓛 → 𝓛|_S is strict, so is 𝓛|_S → 𝓝|_{S₁}, again by (b).

(e) Let k: f^*𝓛 → 𝓝 be the homomorphism given by h. By (d) and the assumption its restriction to each (E₁)_{S_{1,i}} is an isomorphism. So k is an isomorphism of sheaves.

(f) The colimits in (a) are filtered: E has finite coproducts and pushouts, and so any two maps S → S₁ and S′ → S₁ over f factor through one map S ⊔ S′ → S₁, and two maps S → S′ that become equal in S₁ become equal in an object of E over which S′ → S₁ factors. A filtered colimit of integral monoids is integral. So N is integral, and the associated log structure is integral by 8.5(a). ∎

**9.4 ✔ (locally charted log structures).** A log structure 𝓛 on Spf R is *locally charted* if there are a covering family R → R_i in E(R), integral monoids P_i and charts P_i → 𝓛(R_i) of 𝓛 on E(R_i). If it is locally charted, then

(a) 𝓛 is integral, and f^*𝓛 is locally charted for every map f: R → R₁ of complete rings;

(b) one can take a family with one member: with R′ = ∏ R_i and P = ∏ P_i the map P → 𝓛(R′) = ∏ 𝓛(R_i) is a chart of 𝓛 on E(R′).

*Proof.* (a) That a sheaf of monoids is integral can be checked on a covering family, and there it is 8.5(a). For the second claim use 9.3(c) and (d) for the covering family R₁ → R_i ⊗̂_R R₁.

(b) An object of E(R′) is a product ∏ T_i with T_i in E(R_i), and the T_i cover it. So it is enough to show that P → P_i → 𝓛(T_i) is a chart of 𝓛 on E(R_i) for every i. An element of P is the product of an element of P_i and one of ∏_{j≠i} P_j, and the second factor maps to 1. So the log rings of P and P_i over T_i are the same, as in remark 2 of 8.11. ∎

Fine log structures are locally charted, with finitely generated P_i. In [DLMS, 2.3] M_X is fine and saturated.

**9.5 ✔ (strictness modulo I).** Let g: (A, I) → (A′, I′) be a map of bounded prisms, and let 𝓜 and 𝓜′ be integral log structures on E(A, I) and E(A′, I′) for 𝒪. Let h: 𝓜 → g_*𝓜′ be a homomorphism over 𝒪 → g_*𝒪, and h̄ the induced homomorphism from 𝓜̄ to 𝓜̄′ over A/I → A′/I′. Then h is strict if and only if h̄ is.

*Proof.* *A log structure from one modulo I.* Let 𝓝 be a log structure on E(A′, I′) for 𝒪̄. Let 𝓝^♯ be the fibre product of 𝓝 and 𝒪 over 𝒪̄, with the projection to 𝒪. As in the proof of 9.3(b), it is a log structure for 𝒪. The homomorphisms 𝓜 → g_*𝓝^♯ over 𝒪 → g_*𝒪 are the homomorphisms 𝓜̄ → g_*𝓝 over 𝒪̄ → g_*𝒪̄. Indeed such a homomorphism is one from 𝓜 to g_*𝓝 over the map to 𝒪̄, and it maps the sections v with α(v) ∈ 1 + I to 1, because 1 is the only section of 𝓝 with image 1. So it factors through 𝓜̄.

*If h is strict, so is h̄.* The homomorphisms 𝓜̄′ → 𝓝 over 𝒪̄ are the homomorphisms 𝓜′ → 𝓝^♯ over 𝒪. By assumption composition with h identifies them with the homomorphisms 𝓜 → g_*𝓝^♯, and these are the homomorphisms 𝓜̄ → g_*𝓝.

*If h̄ is strict, so is h.* Let h₀: 𝓜 → g_*𝓜₁ be an inverse image. By 9.3(f) 𝓜₁ is integral. Let k: 𝓜₁ → 𝓜′ be the homomorphism with h = k ∘ h₀. By the first part h̄₀ is strict, so k̄ is an isomorphism by 9.3(b). So k is an isomorphism: by 8.6(b) the fibres of 𝓜₁ → 𝓜̄₁ and of 𝓜′ → 𝓜̄′ are torsors under 1 + I. ∎

### The site

**9.6 ✔ (definition).** Let R be a complete ring and 𝓛 a log structure on Spf R. An object of 𝒞(R, 𝓛) is X = (A, I, ρ, 𝓜, σ), where

- (A, I) is a bounded prism and ρ: R → A/I a ring map;
- 𝓜 is an integral log structure on (E(A, I), 𝒪) with a δ_log-structure;
- σ: 𝓛 → ρ_*𝓜̄ is a strict homomorphism over ρ. So 𝓜̄ is the inverse image of 𝓛 on Spf(A/I).

A map X → X′ is a pair of a map g: (A, I, ρ) → (A′, I′, ρ′) in 𝒫(R) and a homomorphism h: 𝓜 → g_*𝓜′ over 𝒪 → g_*𝒪 that is compatible with δ_log, such that h̄ ∘ σ = σ′. Let U: 𝒞(R, 𝓛) → 𝒫(R) be the functor X ↦ (A, I, ρ).

If 𝓛 is locally charted, so is 𝓜̄ for every object, by 9.4(a). No chart on all of A is required, see 9.10. If 𝓛 is not integral, the category can be small. For example, if 𝓛 → ρ_*𝓝 is strict and 𝓝 is not integral, there is no object with the map ρ.

**9.7 ✔ (charts, trivial log structures, change of R).**

(a) Let P → 𝓛(R) be a chart of 𝓛 on E(R), with P integral. Then σ ↦ (P → 𝓛(R) → 𝓜̄(A)) is an isomorphism of categories 𝒞(R, 𝓛) ≅ 𝒞^sh(R, P). So 𝒞(R, 𝓛) is equivalent to 𝒞(R, P), and both equivalences commute with U.

(b) If 𝓛 is the trivial log structure 𝒪^×, then U: 𝒞(R, 𝓛) → 𝒫(R) is an equivalence.

(c) Let f: R → R₁ be a map of complete rings and 𝓛₁ = f^*𝓛. Then 𝒞(R₁, 𝓛₁) is the category of the pairs of an object X of 𝒞(R, 𝓛) and a map R₁ → A_X/I_X of R-algebras.

*Proof.* (a) By 8.5(b) the homomorphisms 𝓛 → ρ_*𝓜̄ over ρ are the homomorphisms P → 𝓜̄(A) over P → R → A/I. By 9.3(c) the first is strict if and only if the second is a chart. The conditions on maps correspond to each other by the uniqueness in 8.5(b). The last claim is 8.8.

(b) The monoid {1} is a chart of 𝒪^×. So this is (a) and 8.12.

(c) Let ρ₁: R₁ → A/I be a map with ρ₁f = ρ. By 9.3(b) the homomorphisms σ: 𝓛 → ρ_*𝓜̄ over ρ are the homomorphisms σ₁: 𝓛₁ → ρ₁_*𝓜̄ over ρ₁. By 9.3(b) σ is strict if and only if σ₁ is. The same uniqueness shows that the conditions on maps agree. ∎

So the category 𝒞(R, P) depends only on the log structure P^a on Spf R. This gives 8.11 again for complete R: if f: P → Q induces isomorphisms of the log rings on an étale cover, then P^a = Q^a.

**9.8 ✔ (theorem).** (a) All maps in 𝒞(R, 𝓛) are strict, and (g, h) is an isomorphism if and only if g is one.

(b) *(base change)* For X in 𝒞(R, 𝓛) and a map g: U(X) → T in 𝒫(R) there is a map X → X_T over g with U(X_T) = T. Let k: T → U(Y) be a map in 𝒫(R). Then composition with X → X_T is a bijection from the maps X_T → Y over k to the maps X → Y over kg.

(c) 𝒞(R, 𝓛) has pushouts along maps that are flat on prisms, and finite products. U preserves them, and the projections of a finite product are epimorphisms in 𝒞(R, 𝓛).

So with the covering families of 𝒫(R) the results 5.5(b), 5.5(c), 5.7, 5.9 and 5.11 hold for 𝒞(R, 𝓛) and all covers.

*Proof.* (a) Let (g, h): X → X′ be a map. As σ and σ′ = h̄ ∘ σ are strict, h̄ is strict by 9.3(b). So h is strict by 9.5. If g is an isomorphism, a strict homomorphism over g is an isomorphism, by its universal property. Its inverse is compatible with δ_log and σ.

(b) Let T = (B, K, ρ_B), and 𝓜_B = g^*𝓜, with the strict homomorphism h: 𝓜 → g_*𝓜_B from 9.3(a). By 9.3(f) 𝓜_B is integral.

*δ_log.* A δ_log-structure on 𝓜 is a homomorphism 𝓜 → R(𝒪) over 𝒪, see the proof of 8.5(c). As R(𝒪) on E(B, K) is a log structure, the composite 𝓜 → R(𝒪) → g_*R(𝒪) factors through exactly one homomorphism 𝓜_B → R(𝒪) over 𝒪. So there is exactly one δ_log-structure on 𝓜_B for which h is compatible with δ_log.

*σ.* By 9.5 h̄ is strict, so σ_B = h̄ ∘ σ is strict by 9.3(b). So X_T = (B, K, ρ_B, 𝓜_B, σ_B) is an object, and (g, h) is a map.

*Universal property.* Let (kg, l): X → Y be a map. By 9.3(b) l factors through exactly one homomorphism l′: 𝓜_B → k_*𝓜_Y over 𝒪 → k_*𝒪. It is compatible with δ_log, because the two homomorphisms from 𝓜_B to k_*R(𝒪) agree on 𝓜, so they are equal by 9.3(b) for the log structure R(𝒪). Moreover l̄′ ∘ σ_B = l̄ ∘ σ = σ_Y.

(c) *Pushouts.* The proof of 6.6(a) uses only (b) and the pushouts in 𝒫(R).

*Products.* Let X_1, …, X_m be objects. An object of E(∏ A_i, ∏ I_i) is a product B = ∏ B_i with B_i in E(A_i, I_i). Let 𝓜(B) = ∏ 𝓜_i(B_i), with δ_log and σ in each component. This is an integral log structure, and σ is strict by 9.3(e) for the covering family ∏ A_i → A_i. A map from T to this object is a family of maps T → X_i. For m = 0 this is the zero prism with 𝓜 = {1}, which is the final object.

*Epimorphisms.* Let a, b: X_i → T be maps that agree on X = ∏ X_j. The map of rings A_X → A_{X_i} is surjective, so a and b agree on the rings. For B_i in E(A_i, I_i) let B be the object of E(∏ A_j, ∏ I_j) with components B_i and 0. Then 𝓜_X(B) → 𝓜_i(B_i) is bijective, since 𝓜_j(0) = {1}. So a and b agree on 𝓜_i.

The last statement follows as in 6.6(c). ∎

So (C1) and (C2) of 5.7 hold for every 𝓛.

### Étale descent

**9.9 ✔ (theorem).** Let R → R′ be a covering map in E(R), for example R′ = ∏ R_i for a covering family. Let R″ = R′ ⊗̂_R R′ and R‴ = R′ ⊗̂_R R′ ⊗̂_R R′, and let 𝓛′, 𝓛″ and 𝓛‴ be the restrictions of 𝓛. Then crystals on 𝒞(R, 𝓛) are equivalent to crystals 𝓕′ on 𝒞(R′, 𝓛′) with an isomorphism ε: q₀^*𝓕′ ≅ q₁^*𝓕′ on 𝒞(R″, 𝓛″) that satisfies the cocycle condition on 𝒞(R‴, 𝓛‴). This holds for modules over X ↦ A_X/J_Xⁿ, for vector bundles, and for F-crystals.

*Proof.* Let F(X) be the set of the maps R′ → A_X/I_X of R-algebras. By 9.7(c) 𝒞(R, 𝓛)_F is 𝒞(R′, 𝓛′). As A_X/I_X is complete, F(X) × F(X) is the set of the maps R″ → A_X/I_X, and similarly for R‴. So the other two categories are 𝒞(R″, 𝓛″) and 𝒞(R‴, 𝓛‴). Let 𝒦 be the class of all covers. (C1) and (C2) hold by 9.8. For (C3′) let X be an object and A = A_X. The map A → A_{R′} is a cover, and A_{R′}/IA_{R′} = R′ ⊗̂_R A/I receives a map from R′. So F is not empty for the base change of X along it. Now 9.1 applies. ∎

For the trivial log structure this is étale descent for crystals on the prismatic site 𝒫(R).

If R′ has a chart P → 𝓛(R′), then 𝒞(R′, 𝓛′) ≅ 𝒞^sh(R′, P) by 9.7(a). The two maps R′ → R″ give two charts of 𝓛″, and both identify 𝒞(R″, 𝓛″) with a category over a chart. This is what remains of the change of charts.

**9.10 ✔ (objects with a chart on A).** Let 𝓛 be locally charted, and let 𝒞_ch(R, 𝓛) be the full subcategory of the X for which 𝓜 has a chart M → 𝓜(A) on E(A, I), for some integral monoid M.

(a) Restriction to 𝒞_ch(R, 𝓛) is an equivalence for crystals of modules over X ↦ A_X/J_Xⁿ, vector bundles and F-crystals.

(b) In general 𝒞_ch(R, 𝓛) ≠ 𝒞(R, 𝓛) (9.13, test 1). This is not in Lean.

*Proof of (a).* Let X → Y be a map with X in 𝒞_ch(R, 𝓛). As it is strict, M → 𝓜_X(A_X) → 𝓜_Y(A_Y) is a chart by 9.3(c), so Y is in 𝒞_ch(R, 𝓛). Now let X be any object, and R → R_i a covering family with charts P_i → 𝓛(R_i). Let R′ = ∏ R_i and P = ∏ P_i as in 9.4(b), and let X′ be the base change of X along A → A_{R′}. Then X → X′ is a cover, X′ is in 𝒞(R′, 𝓛′) ≅ 𝒞^sh(R′, P), and by step 3 of 8.8 𝓜_{X′} has a chart. So the claim is special case 1 of 9.1. ∎

In [K1, 3.3] and [DLMS, 2.3] only objects of 𝒞_ch(R, 𝓛) are log prisms: the log structure and δ_log have to come from a prelog prism (A, I, M). We do not require this in 9.6, because the condition is not local on A, and 9.8 would need an extra argument. By (a) crystals do not see the difference.

### Framed objects that are given locally

**9.11 ✔ (theorem).** Let R → R_i, i = 1, …, m, be a covering family in E(R). For every i let P_i → 𝓛(R_i) be a chart, with P_i as in (P1) of section 7, let (x_{i,j}) be a family of elements of R_i, and let S_i be a framed object of 𝒞(R_i, P_i) for these data (7.5). We regard S_i as an object of 𝒞(R, 𝓛) by 8.8 and 9.7. Let S = ∏ S_i. For indices i₀, …, i_n let R_{i₀…i_n} = R_{i₀} ⊗̂_R … ⊗̂_R R_{i_n}.

(a) Every X in 𝒞(R, 𝓛) has a cover X → C with a map S → C.

(b) In 𝒞(R, 𝓛) the coproducts S_{i₀…i_n} = S_{i₀} ⊔ … ⊔ S_{i_n} exist, and S_{i₀…i_n} lies over R_{i₀…i_n}. The coproduct S^(n) of n + 1 copies of S is ∏ S_{i₀…i_n}, over all (i₀, …, i_n), and its n + 1 maps from S are covers.

(c) So 5.7(b), 5.9 and 5.11 hold for 𝒞(R, 𝓛) and S: a crystal in vector bundles on 𝒞(R, 𝓛) is the same as

- finite projective modules N_i over the rings A_{S_i},
- isomorphisms ε_{ij} between the base changes of N_i and N_j to the ring of S_{ij} = S_i ⊔ S_j, for all i and j,

such that ε_{jk}ε_{ij} = ε_{ik} over the ring of S_{ijk}. For F-crystals there are in addition isomorphisms Φ_i: φ^*N_i[1/I] ≅ N_i[1/I] that are compatible with the ε_{ij}. For modules over X ↦ A_X/J_Xⁿ the N_i are modules over A_{S_i}/Jⁿ.

*Proof.* We call an object S of one of these categories a *Čech object* if its ideal is principal, and if for every object Y with a principal ideal the coproduct Y ⊔ S exists and Y → Y ⊔ S is a cover. By 7.6(c) framed objects of 𝒞(R_i, P_i) are Čech objects. The property is kept by equivalences that commute with the functors to prisms.

*Step 1: étale base change.* Let 𝓛_i be the restriction of 𝓛 to E(R_i). For Y in 𝒞(R, 𝓛) let Y_i be its base change along A → A_{R_i}, for A = A_Y. It is an object of 𝒞(R_i, 𝓛_i). For Z in 𝒞(R_i, 𝓛_i) the maps Y_i → Z in 𝒞(R_i, 𝓛_i) are the maps Y → Z in 𝒞(R, 𝓛), by 9.8(b) and the description of the maps out of A_{R_i} after 9.2.

*Step 2: Y ⊔ S_i.* Let S_i be a Čech object of 𝒞(R_i, 𝓛_i), and let the ideal of Y be principal. Let C_i be the coproduct of Y_i and S_i in 𝒞(R_i, 𝓛_i). Then C_i is the coproduct of Y and S_i in 𝒞(R, 𝓛). Indeed, if Z is an object with maps from Y and from S_i, the second map gives a map R_i → A_Z/I_Z. So Z lies over R_i, and step 1 applies.

*Step 3: products.* Let S = ∏ S_i for Čech objects S_i of 𝒞(R_i, 𝓛_i). Then S is a Čech object of 𝒞(R, 𝓛), and Y ⊔ S = ∏ C_i. The map Y → ∏ Y_i → ∏ C_i is a composite of covers. Let Z be an object with maps from Y and ∏ S_i. The idempotents of ∏ A_{S_i} decompose A_Z, so Z = ∏ Z_i, and the map ∏ S_i → Z is a product of maps S_i → Z_i. With step 2 this gives a map ∏ C_i → ∏ Z_i = Z. It is unique: a map ∏ C_i → Z with the given restriction to ∏ S_i maps the idempotents to the same elements, so it is the product of maps C_i → Z_i.

*Step 4: consequences for a Čech object S of any of these categories.* Every object X has a cover X → Y with a principal ideal, by 7.4 and 9.8(b). So X → Y → Y ⊔ S is a cover that receives a map from S. This is (a). By induction the coproduct S^(n) of n + 1 copies of S exists and has a principal ideal, and the first map S → S^(n) is a cover. The other maps are obtained from it by automorphisms of S^(n).

(b) By steps 1 and 2, S_{i₀…i_n} is the coproduct of S_{i_n} and the base change of S_{i₀…i_{n−1}} to R_{i_n}. An object with maps from S_{i₀}, …, S_{i_n} lies over R_{i₀…i_n}. The formula for S^(n) follows by decomposing the target of a map as in step 3.

(c) (C3) is (a), and S^(1) and S^(2) exist by (b). A module over ∏ A_{S_i} is a family of modules, and the same holds for the descent data. ∎

*Remarks.*

1. For m = 1 and R₁ = R this is 7.7. For P_i = {1} it is a statement on the prismatic site of R without log structures.
2. *Different framings.* The charts P_i and P_j on R_{ij} need not be related. The object S_{ij} is described by 7.1 as an extension of the ring of the base change of S_i to R_{ij}: choose sections of rank one, or adjoin them, for the chart P_j. For the charts in 9.12 these are the coproducts 𝔖_{□,□′} for two framings □ and □′ of [DLMS, §2].
3. If the prisms of the S_i are transversal, so are those of the S_{i₀…i_n}, by the proof of 7.1(c), because the maps from S_{i₀} are flat.

**9.12 (example: semistable formal schemes).** Let k be a perfect field of characteristic p, W = W(k), and 𝒪_K = W[u]/E for an Eisenstein polynomial E. Let R be a complete 𝒪_K-algebra with a log structure 𝓛. Assume that there are a covering family R → R_i in E(R) and framed charts of the R_i as in item 2 of 7.9, with coordinates T_{i,1}, …, T_{i,d_i}, such that e_j ↦ T_{i,j} is a chart ℕ^{d_i} → 𝓛(R_i). By 7.9 the prism S_i = (𝔖_{R_i}, (E)), with the lifts T_{i,j} of the coordinates and δ_log = 0, is framed. So F-crystals on 𝒞(R, 𝓛) are finite projective modules N_i over 𝔖_{R_i} with isomorphisms Φ_i: φ^*N_i[1/E] ≅ N_i[1/E] and compatible descent data ε_{ij} over the rings of the S_{ij}. No Frobenius lift, no coordinates and no chart on all of R are needed.

### Comparison with the literature, tests, Lean files

**9.13 (tests; 1 except the last part, 5 and 6 ✔).**

1. *A log structure without a chart.* Let R = 𝔽_p and q = p². Let 𝓠 be the étale sheaf on E(𝔽_p) that is ℕ² over 𝔽_q, with the Frobenius exchanging the two summands: 𝓠(S) is the set of the locally constant maps from Spec(S ⊗ 𝔽_q) to ℕ² that commute with the Galois group. Let 𝓛 = 𝓠 × 𝒪^×, with α(a, v) = v where a = 0 and α(a, v) = 0 where a ≠ 0. On E(𝔽_q) this is the log structure associated with ℕ² → 𝔽_q, e_i ↦ 0, so 𝓛 is locally charted. It has no chart on E(𝔽_p). Indeed 𝓠(𝔽_p) = ℕ·(1, 1). If P → 𝓛(𝔽_p) were a chart, every section of 𝓠 over 𝔽_q would come from P on a cover. But P maps to ℕ·(1, 1). As Spec 𝔽_p is a point, passing to open subsets does not help: charts exist étale locally and not Zariski locally.
   *An object that is not in 𝒞_ch.* By 9.2(d) and 8.1(c) 𝓠 is also a sheaf on E(ℤ_p, (p)). Let 𝓜 = 𝓠 × 𝒪^× there, with the same formula for α and δ_log(a, v) = δ(v)v^{−p}. Then (ℤ_p, (p), 𝓜) with the evident σ is an object of 𝒞(𝔽_p, 𝓛), and by the same argument 𝓜 has no chart on E(ℤ_p, (p)). So the condition in [K1, 3.3] excludes it, and 9.10(b) holds.
2. *Line bundles.* The log structure of 8.13, test 2, for a line bundle ℒ on Spec A gives a second example. Let A be a complete ring without p-torsion, with a lift φ of the Frobenius, R = A/p, and 𝓛 the log structure on Spf R of the same kind for ℒ/p. For a generator s of ℒ^{⊗n} over B let δ_log(s) be defined by c(φ^*s) = s^p(1 + pδ_log(s)), where c: φ^*ℒ ≅ ℒ^{⊗p} is a lift of the canonical isomorphism modulo p. It exists because φ^*ℒ is projective, and it is an isomorphism because p is in the Jacobson radical. If ℒ is not trivial, this is an object of 𝒞(R, 𝓛) that is not in 𝒞_ch.
3. *Descent data are needed.* Let R = 𝔽_p and R′ = 𝔽_q with q = p², without log structure. Then S = (W(𝔽_q), (p)) is the initial object of 𝒫(𝔽_q), and 𝔽_q ⊗ 𝔽_q = 𝔽_q × 𝔽_q. So S^(1) has the ring W(𝔽_q) × W(𝔽_q), one factor for each element of the Galois group. By 9.11 a crystal in vector bundles on 𝒫(𝔽_p) is a finite free W(𝔽_q)-module with a semilinear action of the Galois group. By 5.12 it is a finite free ℤ_p-module. The two descriptions agree by Galois descent.
4. *The crystals for test 1.* Here S₁ is the framed object of 𝒞(𝔽_q, ℕ²) for e_i ↦ 0. By 7.1 its ring is the completed divided power algebra over W(𝔽_q) in two variables y₁, y₂, as in item 5 of 7.9. The ring 𝔽_q ⊗ 𝔽_q has one factor for the identity and one for the Frobenius, and on the second one the two charts differ by the exchange of e₁ and e₂. So by 9.9 a crystal on 𝒞(𝔽_p, 𝓛) is a crystal on 𝒞(𝔽_q, ℕ²) with an action of the Galois group, where the Frobenius acts semilinearly over W(𝔽_q) and exchanges e₁ and e₂, hence y₁ and y₂. This is what the monodromy does to the two branches of a node.
5. *Strictness of σ is needed.* If σ: 𝓛 → ρ_*𝓜̄ were any homomorphism, then for 𝓛 = 𝒪^× every integral log structure with δ_log would be allowed, and 9.7(b) would be wrong. This is test 5 of 8.13.
6. *The zero ring.* For R = 0 the category 𝒞(0, 𝓛) has the zero prism as its only object, up to isomorphism, and all statements hold.

In Lean, the log structure of test 1 is the one associated with the free monoids on the roots of a polynomial T² + bT + c in the algebras S/p, where all generators are sent to 0. The polynomial has the roots x and x^p for an x in 𝔽_q that is not in 𝔽_p. Over 𝔽_q a third root coincides on every connected piece with one of the two, so this is the log structure above. The proof that there is no chart is the same in terms of roots: if P → 𝓛(𝔽_p) were a chart, the generator of a root r would agree on a cover, up to a unit, with the image of an element of P, which the Frobenius fixes. So r and r^p would give the same section up to units, over a non-zero algebra. The statement is proved for every object whose reduction is a field with a quadratic Galois extension of this kind. The object of 𝒞(𝔽_p, 𝓛) that is not in 𝒞_ch is on paper only, and so are tests 2, 3 and 4.

**9.14 (comparison with the literature).** Let X be a p-adic formal scheme with bounded p-power torsion and M_X a fine and saturated log structure on it.

*Affine case.* Let X = Spf R. Affine formal schemes that are étale over X form a basis of its étale site, and they are the Spf S with S in E(R). So log structures on X are the log structures of 9.3. The comparison in 8.10(b), with 9.7(a) replaced by the definition 9.6, shows that the opposite of 𝒞_ch(R, M_X) is the strict site (X, M_X)^str of [DLMS, 2.3]. In that definition the maps Spf(A/I) → X must have saturated charts étale locally, which holds because M_X has such charts and σ is strict. By 9.10 crystals on (X, M_X)^str are crystals on 𝒞(R, M_X).

*General case.* This is section 11. There the map R → A/I is replaced by a map Spf(A/I) → X. The results 9.8 to 9.11 hold in this generality, and the comparison with [DLMS, 2.3] is 11.14, with a complete proof also for the affine case. 11.14 is proved in Lean.

*Not contained in this section:* the larger site of [DLMS, 2.3] in which the maps to (X, M_X) need not be strict; cohomology (section 10); crystals on the complement of V(p, I) (*analytic* F-crystals). For the last ones 9.1 needs descent of vector bundles on these open subsets. [DLMS] use a theorem of Mathew (*Faithfully flat descent of almost perfect complexes in rigid geometry*, 7.8) for this.

**9.15 (Lean files).** Paths are relative to `LogPrismatic/LogPrismatic/`. All files are in the state "proved, not offered". Stage 7 moved the general part of stage 6 to the folder `Etale/`, see the remarks below.

| File | Content | Roadmap of Tau Ceti |
|---|---|---|
| `Crystal/FiberDescent.lean` | 9.1; no prisms | [III], §7.2 |
| `Category/CoveringFamilies.lean` | finite covering families and the sheaf condition for elements | none (general theory of sites) |
| `Etale/Geometry.lean` | the properties of étale sites that log structures need, as a class | [IV], §8.0a |
| `Etale/CompleteRing.lean`, `Flat/AdicGluing.lean` | 9.2(a) and (b) for complete rings | [IV], §8.0a |
| `Prismatic/Etale/{StructureSheaf,Spf}.lean` | E(A, I) and E(R) are examples; 9.2 | [IV], §8.0a |
| `Etale/{Pullback,InverseImage}.lean` | 9.3(a), (b), (c), (f) | CrystallineCohomology, CR.5:log-algebra.1; [IV], §8.5 |
| `Etale/Restriction.lean` | 9.3(d), (e) | CrystallineCohomology, CR.5:log-algebra.1 |
| `Etale/{LocallyCharted,DisjointCover}.lean` | 9.4; log structures on disjoint unions | CrystallineCohomology, CR.5:log-algebra.1 |
| `Etale/Trivial.lean` | the trivial log structure | CrystallineCohomology, CR.5:log-algebra.1 |
| `Prismatic/Etale/{StrictReduction,QuotientLog}.lean` | 9.5, and log structures on Spf(A/I) in two ways | [IV], §8.5 |
| `Prismatic/Log/{LogPrismOver,LogPrismChart,LogPrismRestrict}.lean` | 9.6, 9.7 | [IV], §§8.0a, 8.20 |
| `Prismatic/Etale/{DeltaLogInverseImage,Product,SiteProduct}.lean`, `Prismatic/Log/{LogPrismBaseChange,LogPrismSite}.lean` | 9.8, and step 3 of 9.11 | [IV], §8.20 |
| `Prismatic/Log/{EtaleDescent,GlobalChart}.lean` | 9.9, 9.10 | [III], §7.2; [IV], §8.20 |
| `Prismatic/CechObject.lean` | Čech objects, step 4 of 9.11 | [III], §7.2 |
| `Prismatic/Log/{EtaleBaseChange,CechObjectCover}.lean`, `Prismatic/Etale/CechObjectProduct.lean` | 9.11; the second file has the part that is the same in 11.9 | [IV], §8.20 |
| `Examples/{Monodromy,LogSite}.lean` | 9.13 | |

| Statement | Lean |
|---|---|
| 9.1 | `Fiber.isEquivalence_crystalToDatum`, `Fiber.isEquivalence_vectorBundleToDatum`, `Fiber.isEquivalence_fCrystalToDatum`; step 1 `Fiber.isEquivalence_toDatum`, `Fiber.isEquivalence_toFDatum`; step 2 as in 5.7, `Crystal.isEquivalence_restrict` |
| 9.2 | `CompleteRing`, `EtaleRing`, and an instance of `EtaleGeometry` for `SpfCat`; (a) `CompleteRing.exists_isEtale`, `CompleteRing.existsUnique_lift`, `EtaleGeometry.exists_isPushout`, an instance of `EssentiallySmall`; (b) `SpfCat.hasUniqueGluing_ring`; (c) `EtaleGeometry.push`, `EtaleGeometry.exists_isCovering_over`; (d) by definition of `SpfCat`, see below |
| 9.3 | `EtaleGeometry.PrelogStructure.IsInverseImage`; (a) `EtaleGeometry.exists_pullback`, `EtaleGeometry.PrelogStructure.exists_isInverseImage`; (b) `EtaleGeometry.PrelogStructure.IsInverseImage.existsUnique_factor_over`, `EtaleGeometry.PrelogStructure.IsInverseImage.comp_iff`; (c) `EtaleGeometry.PrelogStructure.IsChart.isInverseImage_iff`; (d) `EtaleGeometry.PrelogStructure.isInverseImage_restrictHom`; (e) `EtaleGeometry.PrelogStructure.isInverseImage_of_cover`; (f) `EtaleGeometry.PrelogStructure.IsInverseImage.isCancelMul` |
| 9.4 | `EtaleGeometry.PrelogStructure.IsLocallyCharted`; (a) `EtaleGeometry.PrelogStructure.IsLocallyCharted.isCancelMul`, `EtaleGeometry.PrelogStructure.IsLocallyCharted.of_isInverseImage`; (b) `EtaleGeometry.IsDisjointCover.hasIntegralChart` |
| 9.5 | `EtaleGeometry.PrelogStructure.isInverseImage_reductionHomOver_iff` |
| 9.6 | `LogPrismOver`, `LogPrismOver.toPrismsOver` |
| 9.7 | (a) `LogPrismOver.toSheafLogPrism`, `LogPrismOver.isEquivalence_toSheafLogPrism`; (b) `LogPrismOver.isEquivalence_toPrismsOver`; (c) `LogPrismOver.toElements`, `LogPrismOver.isEquivalence_toElements` |
| 9.8 | (a) `LogPrismOver.isInverseImage_log`, `LogPrismOver.isIso_iff`; (b) `LogPrismOver.exists_baseChange`, `LogPrismOver.existsUnique_desc`; (c) instances of `HasFlatPushouts`, `HasFiniteProducts`, `PreservesFiniteProducts` and `HasEpiProjections`, which give the topology `flatTopology (LogPrismOver.toPrism 𝓛)` |
| 9.9 | `LogPrismOver.isEquivalence_crystalToDatum`, `LogPrismOver.isEquivalence_vectorBundleToDatum`, `LogPrismOver.isEquivalence_fCrystalToDatum`; the categories over R″ and R‴ `LogPrismOver.isEquivalence_toPairs`, `LogPrismOver.isEquivalence_toTriples` |
| 9.10(a) | `LogPrismOver.hasGlobalChart`, `LogPrismOver.isEquivalence_restrict_hasGlobalChart`, `LogPrismOver.isEquivalence_restrict_vectorBundle_hasGlobalChart`, `LogPrismOver.isEquivalence_restrict_fCrystal_hasGlobalChart` |
| 9.11 | `IsCechObject`; step 1 `LogPrismOver.exists_etaleBaseChange`; step 2 `LogPrismOver.exists_isUniversalLift`, `IsCechObject.exists_coproduct_of_isUniversalLift`; step 3 `LogPrismOver.isCechObject_of_isLimit`; step 4 `IsCechObject.exists_selfCoproduct`, `IsCechObject.crystalEquivalence`, `IsCechObject.vectorBundleEquivalence`, `IsCechObject.fCrystalEquivalence`; for framed objects over charts `LogPrismOver.exists_isCechObject_of_isFramed` |
| 9.13 | test 1 `EtaleGeometry.exists_isLocallyCharted_not_hasIntegralChart`, `SpfCat.exists_isLocallyCharted_not_hasIntegralChart_zmod`; test 5 `IsTrivial.of_isInverseImage`, `IsTrivial.exists_isOver` |

Not formalized: 9.10(b), 9.12, 9.14, the remarks, and the parts of the tests named at the end of 9.13.

Differences between Lean and the text. None of them weakens a statement that is marked ✔.

- *One theory for all étale sites.* The definitions of stage 6 were made for the sites E(A, I). They are now stated for any category with étale sites (`EtaleGeometry`), whose axioms are 8.1(b), (c) and the notion of covering family. Examples are the bounded prisms, with E(A, I), and the category `SpfCat`, which has the complete rings R, with E(R), and the bounded prisms, which stand for Spf(A/I). The maps from R to (A, I) in it are the ring maps R → A/I. So the étale site of Spf(A/I) is E(A, I) by definition, and the equivalence E(A, I) → E(A/I) of 9.2(d) is not needed and not proved.
- *9.2(a).* The equivalence with étale R/p-algebras is not stated as one. Proved is that every étale R/p-algebra comes from E(R), and that maps out of objects of E(R) are determined by their reductions.
- *9.4(b)* is proved for a cover of any object by disjoint pieces, not in terms of the ring ∏ R_i.
- *9.5 and 9.8.* The first version of the proofs used charts étale locally. The proofs above need none, so 9.6 to 9.9 hold for every 𝓛.
- *9.8(c).* A finite product of log prisms is constructed from the gluing of log structures on disjoint pieces (`EtaleGeometry.IsDisjointCover.exists_logStructure`), so that objects of E(∏ A_i, ∏ I_i) need not be written as products. The projections are epimorphisms because they are strict.
- *9.9.* Crystals with descent datum are stated on the categories of the pairs of an object X of 𝒞(R, 𝓛) and one, two or three maps R′ → A_X/I_X. That these are 𝒞(R′, 𝓛′), 𝒞(R″, 𝓛″) and 𝒞(R‴, 𝓛‴) is proved separately.
- *9.11.* The first version of the proof restricted the framed objects S_i to étale R_i-algebras. With step 1 this is not necessary. The description of a crystal by modules N_i over the rings of the single S_i is not spelled out. In Lean a crystal is a module over ∏ A_{S_i} with a descent datum over the rings of S^(1) and S^(2). The coproduct of two products is computed in `existsUnique_of_isLimit_prod`, which gives S^(1) = ∏ S_{ij}.

*Replacing parts of this section.* 9.1 mentions no log structures and can be offered on its own, and so can the folder `Etale/`, which mentions prisms only in comments. When Tau Ceti has the étale site of a formal scheme, it has to be shown to be an `EtaleGeometry`, in one place. Inverse images are used only through 9.3(b) to (f).

## 10. Cohomology

This is stage 8. It computes the cohomology of prismatic crystals on every site of sections 5 to 9 by an explicit complex. The Lean files are listed in 10.13. The main results are:

- on an object of the site, vector bundles 𝓕 and their quotients 𝓕/J^m and 𝓕/I^k have no higher cohomology (10.4);
- if S is an object that covers, with self-coproducts S^(n), the cohomology of the site is that of the complex 𝓕(S) → 𝓕(S^(1)) → 𝓕(S^(2)) → … (10.6). For framed objects this complex is explicit;
- the same for relative sites over a base prism, with log structures on the base and on R, and base change in the base (10.9, 10.10).

There is one proof for all sites. If the log structures are trivial, 10.6 describes the prismatic cohomology of R. The general part (10.2, 10.3 and 10.5) mentions no prisms, so that it can be used for other sites, for example crystalline ones.

References: [BS, 3.12] for the vanishing on objects, [BS, 4.17, 4.18] and [K1, 4.7] for the complexes, [I, §§1.1, 1.7, 1.8] and [IV, §§8.18 to 8.21] for the roadmaps.

### Setting

**10.1 ✔ (sites and their cohomology).** Let 𝒞 be a category and 𝒦 a class of morphisms of 𝒞 that contains the identities, is closed under composition, and satisfies

- (K) for X → Y in 𝒦 and any X → X′ the pushout Y ⊔_X X′ exists, and X′ → Y ⊔_X X′ is in 𝒦.

As before, arrows go in the direction of the rings, and a presheaf is a covariant functor on 𝒞. We consider two topologies.

- The 𝒦-topology: a sieve on X is covering if it contains a map X → Y in 𝒦. By (K) this is a topology, and G is a sheaf if and only if G(X) → G(Y) ⇉ G(Y ⊔_X Y) is an equalizer for all X → Y in 𝒦.
- If 𝒞 has finite products, the topology with finite covering families: X → Y_i, i = 1, …, m, is covering if X → ∏ Y_i is in 𝒦. We use it only where it is a topology whose sheaves are the 𝒦-sheaves G with G(∏ Y_i) = ∏ G(Y_i) for all finite families. By 5.5(b), 6.6(c) and 9.8 this is so for 𝒫(R), 𝒫(R/A), 𝒞(R, P) and 𝒞(R, 𝓛) with all covers.

For X → Y in 𝒦 let Y^(n) be the pushout of n + 1 copies of Y over X. For a presheaf 𝓕 of abelian groups let C(X → Y, 𝓕) be the complex

  𝓕(Y^(0)) → 𝓕(Y^(1)) → 𝓕(Y^(2)) → …, with 𝓕(Y^(n)) in degree n,

whose differentials are the alternating sums of the maps given by the injections {0, …, n} → {0, …, n + 1}. It has an augmentation 𝓕(X) → 𝓕(Y^(0)).

For a sheaf 𝓕 of abelian groups Hⁱ(X, 𝓕) is the i-th derived functor of 𝓕 ↦ 𝓕(X), and Hⁱ(𝒞, 𝓕) that of the global sections Γ(𝒞, 𝓕) = lim_X 𝓕(X), that is, the compatible families of elements of the 𝓕(X). For an object X let ℤ[X] be the sheaf associated with T ↦ ℤ[Hom(X, T)], the free abelian group on the maps, and let ℤ be the constant sheaf. Then Hⁱ(X, 𝓕) = Extⁱ(ℤ[X], 𝓕) and Hⁱ(𝒞, 𝓕) = Extⁱ(ℤ, 𝓕).

*Set theory.* The categories of prisms are not small. Sheafification and enough injectives exist for sheaves with values in a larger universe, in which 𝒞 is small. The groups Hⁱ are defined there. For the sheaves below 10.4 and 10.6 show that the result is given by a complex in the original universe, so it does not depend on the choice.

**10.2 ✔ (lemma: left resolutions).** Let … → Q₁ → Q₀ → Q → 0 be an exact sequence of abelian sheaves, 𝓕 an abelian sheaf and i ≥ 1. Assume Ext^b(Q_a, 𝓕) = 0 for all a ≥ 0 and 0 < b < i. Then the kernel of Extⁱ(Q, 𝓕) → Extⁱ(Q₀, 𝓕) is isomorphic to Hⁱ of the complex Hom(Q₀, 𝓕) → Hom(Q₁, 𝓕) → …. In every case Hom(Q, 𝓕) is its H⁰.

*Proof.* Let Z₀ be the kernel of Q₀ → Q and Z_a the kernel of Q_a → Q_{a−1} for a ≥ 1. So 0 → Z₀ → Q₀ → Q → 0 and 0 → Z_a → Q_a → Z_{a−1} → 0 are exact. The kernel in question is the cokernel of Ext^{i−1}(Q₀, 𝓕) → Ext^{i−1}(Z₀, 𝓕). If i = 1, this is Hom(Z₀, 𝓕) modulo Hom(Q₀, 𝓕). If i > 1, it is Ext^{i−1}(Z₀, 𝓕), and the sequences for a = 1, …, i − 2 give Ext^{i−1}(Z₀, 𝓕) ≅ Ext^{i−2}(Z₁, 𝓕) ≅ … ≅ Ext¹(Z_{i−2}, 𝓕), because Ext^b(Q_a, 𝓕) = 0 for the b that occur, which satisfy 1 ≤ b ≤ i − 1. The last group is Hom(Z_{i−1}, 𝓕) modulo Hom(Q_{i−1}, 𝓕). So for all i ≥ 1 we get Hom(Z_{i−1}, 𝓕) modulo Hom(Q_{i−1}, 𝓕). As Q_{i+1} → Q_i → Z_{i−1} → 0 is exact, Hom(Z_{i−1}, 𝓕) is the kernel of Hom(Q_i, 𝓕) → Hom(Q_{i+1}, 𝓕). ∎

### Vanishing on objects

**10.3 ✔ (theorem).** Let 𝒞 and 𝒦 be as in 10.1, with one of the two topologies. Let 𝓕 be a presheaf of abelian groups such that

- (A1) 𝓕(∏ X_i) = ∏ 𝓕(X_i) for finite families, if the second topology is used;
- (A2) 0 → 𝓕(X) → 𝓕(Y^(0)) → 𝓕(Y^(1)) → … is exact for all X → Y in 𝒦.

Then 𝓕 is a sheaf, and Hⁱ(X, 𝓕) = 0 for all objects X and all i > 0.

*Proof.* The sheaf condition is the beginning of (A2), with (A1).

*Step 1.* For X → Y in 𝒦 the sequence … → ℤ[Y^(1)] → ℤ[Y^(0)] → ℤ[X] → 0 is exact. Before sheafification its value at T is the direct sum, over the maps x: X → T, of the sequences

  … → ℤ[F_x × F_x] → ℤ[F_x] → ℤ → 0,

where F_x is the set of the maps Y → T over x, because maps Y^(n) → T over x are families of n + 1 elements of F_x. If F_x is not empty, this is exact: for f ∈ F_x the maps (f₀, …, f_n) ↦ (f, f₀, …, f_n) are a contraction. A given section over T involves finitely many x. The pushout T → T ⊔_X Y along x is in 𝒦, and over it F_x is not empty. After finitely many such steps, whose composite is in 𝒦, all F_x that occur are not empty, and a cycle becomes a boundary. So the sequence of the associated sheaves is exact.

*Step 2.* We show by induction on i ≥ 1 that Hⁱ(X, 𝓕) = 0 for all X. Assume H^b(X, 𝓕) = 0 for all X and 0 < b < i. Let ξ ∈ Hⁱ(X, 𝓕). There is a covering family X → Y_j such that ξ maps to 0 in all Hⁱ(Y_j, 𝓕): represent ξ by a section of an injective resolution of 𝓕 that is a cocycle, which is locally a coboundary. For the second topology let Y = ∏ Y_j. As 𝓘(Y) = ∏ 𝓘(Y_j) for every sheaf 𝓘, we have Hⁱ(Y, 𝓕) = ∏ Hⁱ(Y_j, 𝓕). So in both cases there is a map X → Y in 𝒦 such that ξ maps to 0 in Hⁱ(Y, 𝓕). By 10.2, applied to step 1, ξ lies in a group that is isomorphic to Hⁱ of the complex 𝓕(Y^(•)). This is 0 by (A2). ∎

This is Cartan's criterion, Stacks, Tag 03F9. The proof is written out because it needs only single covers in 𝒦, and for the use of 10.2 in 10.5.

**10.4 ✔ (theorem; [BS, 3.12] for 𝒪 and 𝒪̄).** Let 𝒞, U and 𝒦 satisfy (C1) and (C2) of 5.7, with 𝒦 closed under composition, and let 𝒪(X) = A_X. In the following cases 𝓕 satisfies (A2), and also (A1) on 𝒫(R), 𝒫(R/A), 𝒞(R, P) and 𝒞(R, 𝓛):

(a) 𝓕 is a crystal of modules over X ↦ A_X/J_X^m for some m ≥ 1;

(b) 𝓕 is a crystal in vector bundles over 𝒪;

(c) 𝓕 = 𝓔/I^k𝓔 for a crystal 𝓔 as in (b) and k ≥ 1. The case 𝓔 = 𝒪, k = 1 is 𝒪̄;

(d) 𝓕 = 𝓔[1/I] for a crystal 𝓔 as in (b).

So Hⁱ(X, 𝓕) = 0 for all objects X and i > 0.

*Proof.* (A1) holds for (a) and (b) by 5.7(c) and 5.9, and it passes to (c) and (d), because an element of a product of rings is given by its components, and finite products commute with quotients and filtered unions. Let X → Y be in 𝒦.

(a) Let A = A_X/J_X^m and B = A_Y/J_Y^m. By 5.1(a) B is faithfully flat over A, and by 5.3(b) the ring of Y^(n) modulo J^m is the (n+1)-fold tensor product of B over A. So (A2) is the exactness of 0 → M → B ⊗_A M → B ⊗_A B ⊗_A M → … for M = 𝓕(X), which holds for faithfully flat B (Stacks, Tag 023M).

(b) Let K_m be the augmented complex of (A2) for 𝓕/J^m. It is exact by (a), and the maps K_{m+1} → K_m are surjective in all degrees. As 𝓕(Y^(n)) is finite projective over a complete ring, it is the limit of the 𝓕(Y^(n))/J^m. So the augmented complex K of 𝓕 is lim K_m. It is exact: let Z_m be the cycles of K_m in some degree. They are the image of the preceding term, so Z_{m+1} → Z_m is surjective. Let z = (z_m) be a cycle of K. Choose w_1 with d w_1 = z_1. Given w_m with d w_m = z_m, choose any w′ with d w′ = z_{m+1}. Then w_m − (w′ mod J^m) is a cycle in K_m, so it lifts to a cycle in K_{m+1}. Add this lift to w′ to get w_{m+1} with d w_{m+1} = z_{m+1} that maps to w_m. So z = d(w_m).

(c) Let 𝔞_{X,m} = (p^m) + I_X^k. It contains J_X^{m+k}, so 𝓔/𝔞_m𝓔 is a crystal as in (a), for m + k. By B1 the ring A_X/I_X^k is p-adically complete, so the finite projective module 𝓔(X)/I^k over it is the limit of the 𝓔(X)/𝔞_{X,m}. Now the argument in (b) applies.

(d) As I_Y = I_X A_Y is invertible, X ↦ I_X^{−n} is a vector bundle of rank one, and so 𝓔 ⊗ I^{−n} is a vector bundle. 𝓔[1/I] is the union of these by 5.10. A filtered union of exact complexes is exact. ∎

*Lean proves 10.4 in a slightly different way.* In (a) the base change of the complex along A → B is the complex of Y → Y ⊔_X Y. This map has a retraction, so the complex is exact, and as B is faithfully flat over A so is the original one. No tensor products of several factors occur. In (d) A_X[1/I] is flat over A_X, and the complex of 𝓔[1/I] is the base change of that of 𝓔 to A_X[1/I], so it is exact.

*Remarks.*

1. (b) contains the twists 𝓔 ⊗ I^k for all k ∈ ℤ. For 0 → 𝓔 ⊗ I^k → 𝓔 → 𝓔/I^k → 0 the sequence of sections over every object is exact.
2. If p is regular on all rings A_X, for example on the subcategory of transversal prisms in 7.10, the same holds for 𝓔/p^m and 𝓔[1/I]/p^m, by the exact sequences of complexes 0 → K → K → K/p^m → 0. In general the quotient 𝓔/p^m has to be replaced by the complex 𝓔 → 𝓔 given by p^m.
3. In (a) nothing is assumed on the modules. In (b) one can replace vector bundles by systems (𝓕_m) of crystals as in (a) with 𝓕_{m+1}/J^m = 𝓕_m and 𝓕 = lim 𝓕_m, with the same proof.

### Čech complexes of a covering object

**10.5 ✔ (theorem).** Let 𝒞 and 𝒦 be as in 10.1, with one of the two topologies, and let S be an object such that

- (C3) for every X there is an object C with a map X → C in 𝒦 and a map S → C;
- the coproducts S^(n) of n + 1 copies of S exist for all n ≥ 0.

Let 𝓕 be a sheaf of abelian groups with Hⁱ(S^(n), 𝓕) = 0 for all i > 0 and n ≥ 0. Then Hⁱ(𝒞, 𝓕) is, for all i ≥ 0, the i-th cohomology of the complex

  C(S, 𝓕): 𝓕(S) → 𝓕(S^(1)) → 𝓕(S^(2)) → …

*Proof.* The sequence … → ℤ[S^(1)] → ℤ[S] → ℤ → 0 is exact. Before sheafification its value at T is … → ℤ[F × F] → ℤ[F] → ℤ → 0 for F = Hom(S, T), which is exact if F is not empty. By (C3) every T has a map in 𝒦 to an object for which this is so. By assumption Ext^b(ℤ[S^(n)], 𝓕) = 0 for all b > 0. So the kernel in 10.2 is all of Extⁱ(ℤ, 𝓕), and it is the cohomology of the complex of the Hom(ℤ[S^(n)], 𝓕) = 𝓕(S^(n)). ∎

The isomorphism is natural in 𝓕. It is natural in S too: a map S → S′ of two such objects gives a map of the exact sequences over the identity of ℤ, so the map C(S, 𝓕) → C(S′, 𝓕) induces the identity on Hⁱ(𝒞, 𝓕). In particular it does not depend on the map S → S′.

**10.6 (corollary: the cohomology of prismatic crystals; ✔ except for the terms in (c)).** Let 𝓕 be one of the sheaves in 10.4, on one of the following categories, with all covers.

(a) *Without log structures.* Let S be a framed object of 𝒫(R), that is, of 𝒞(R, {1}), for a family (x_j) in R. Then Hⁱ(𝒫(R), 𝓕) = Hⁱ(C(S, 𝓕)). The ring of S^(n) is obtained from A_S by adjoining elements t_{i,j} ≡ t_j modulo I with δ(t_{i,j}) = 0, for 1 ≤ i ≤ n (7.6(d)).

(b) *With a chart.* Let P satisfy (P1), and let S be a framed object of 𝒞(R, P). Then Hⁱ(𝒞(R, P), 𝓕) = Hⁱ(C(S, 𝓕)). Here units v_{i,j} ∈ 1 + I with δ(v_{i,j}) = 0 are adjoined for the basis of P^gp, and elements t_{i,j} as in (a) for the other coordinates.

(c) *With framings that are given locally.* In the situation of 9.11 Hⁱ(𝒞(R, 𝓛), 𝓕) is the cohomology of the complex with the term ∏ 𝓕(S_{i₀…i_n}) in degree n, the product over all (i₀, …, i_n). So it combines the Čech complex of the cover with those of the framed objects.

(d) *Independence of the choices.* The complexes for two framed objects, for different charts of the same log structure, or for different covers in (c), have the same cohomology. The groups do not change if 𝒞(R, P) is replaced by a category 𝒟 as in 7.10 with the 𝒦-topology for its covers, for example by the transversal prisms with a principal ideal if S is one of them.

*Proof.* Vanishing on objects is 10.4. (C3) and the S^(n) are 7.6(c) and (d) for (a) and (b). For (c) S = ∏ S_i is a Čech object, and they are step 4 of 9.11; the terms are 9.11(b) and (A1). (d) The groups on the left-hand side of (a) to (c) do not depend on S, and equivalences of categories that commute with the functor to prisms preserve them, so 6.11 and 9.7 apply. For 𝒟 the proof of 7.10 shows (C3) and that the S^(n) are the same as in 𝒞(R, P). So by 10.5 the same complex computes both sides. ∎

For item 1 of 7.9 this computes the cohomology of crystals over 𝒪_K, with and without log structure, by complexes that begin with W⟦u⟧ → W⟦u⟧^(1). For item 2 it does so for smooth and semistable framed charts.

**10.7 ✔ (first properties).** Let 𝒞, S and 𝓕 be as in 10.6.

(a) H⁰(𝒞, 𝓕) = {x ∈ 𝓕(S) : p₀(x) = p₁(x) in 𝓕(S^(1))}. If R is such that 𝒞 has an initial object X₀, then H⁰(𝒞, 𝓕) = 𝓕(X₀) and Hⁱ(𝒞, 𝓕) = 0 for i > 0.

(b) For a vector bundle 𝓕 there are exact sequences 0 → lim¹ H^{i−1}(𝒞, 𝓕/J^m) → Hⁱ(𝒞, 𝓕) → lim Hⁱ(𝒞, 𝓕/J^m) → 0.

(c) The maps φ: A_X → A_X form a map of sheaves of rings 𝒪 → 𝒪. It acts on Hⁱ(𝒞, 𝒪), and on C(S, 𝒪) term by term. For an F-crystal (𝓕, Φ) the map x ↦ Φ(1 ⊗ x) is a φ-semilinear map of sheaves 𝓕 → 𝓕[1/I]. It induces maps Hⁱ(𝒞, 𝓕) → Hⁱ(𝒞, 𝓕[1/I]). If the F-crystal is effective, it is a map 𝓕 → 𝓕 and acts on Hⁱ(𝒞, 𝓕).

*Proof.* (a) The first statement is the definition of the complex. An initial object S = X₀ satisfies (C3) with C = X, and S^(n) = X₀. The complex is 𝓕(X₀) in all degrees with the differentials 0, id, 0, id, ….

(b) By the proof of 10.4(b) C(S, 𝓕) is the limit of the complexes C(S, 𝓕/J^m), with surjective transition maps, so this is the usual sequence for such limits.

(c) follows from functoriality, since Φ is compatible with all maps of 𝒞. ∎

*Remark.* φ does not extend to A[1/I] in general: φ(E) is not a unit in W⟦u⟧[1/E]. It extends to A[1/I]/p^m, because φ(d) = d^p + pδ(d) is a unit there if I = (d). So if p is regular on the rings A_X, the map in (c) is an endomorphism of 𝓕[1/I]/p^m, to which 10.4 applies by remark 2 after 10.4. This is the form that is needed for étale cohomology.

### Relative sites

For comparisons with other cohomology theories one needs a fixed base prism, such as the Breuil–Kisin prism of 𝒪_K. The base carries a log structure too, for example ℕ → W⟦u⟧, 1 ↦ u.

**10.8 ✔ (definition).** Let P₀ → R₀ and P → R be charts, R₀ → R a ring map and f: P₀ → P a homomorphism that is compatible with it. An object X of 𝒞(R, P) gives an object X|₀ of 𝒞(R₀, P₀): it has the same prism, with R₀ → R → A_X/I_X, and the monoid M_X ×_P P₀. Let B be an object of 𝒞(R₀, P₀). The category 𝒞((R, P)/B) has as objects the X in 𝒞(R, P) with a map B → X|₀ in 𝒞(R₀, P₀), and as morphisms the maps in 𝒞(R, P) that commute with the maps from B.

- (T1) and (T3) hold for M_X ×_P P₀ → P₀, because its fibres are fibres of M_X → P, and (T2) is clear. So X|₀ is defined.
- For P₀ = P = {1}, a bounded prism B = (A, I) and R₀ = A/I this is 𝒫(R/A) of 5.5.
- If B is an initial object of 𝒞(R₀, P₀), then 𝒞((R, P)/B) = 𝒞(R, P).
- X ↦ X|₀ preserves pushouts along flat maps and finite products, because these are determined by their prisms and by the monoids in 6.6. So 𝒞((R, P)/B) has them, and they are those of 𝒞(R, P). The results of 5.5, 5.7, 5.9, 5.11 and 10.4 hold for it, with all covers.

**10.9 ✔ (relative framings).** Assume

- (P2) P₀ and P are integral, f: P₀^gp → P^gp is injective, and P^gp/P₀^gp is a free abelian group, with a basis given by the classes of elements (b_j)_{j ∈ N} of P^gp;
- the ideal of B is principal, and s₀: P₀ → M_B is a section of rank one.

Let (x_j)_{j ∈ N′} be a family in R. A *relative framing* of an object X is a framing (s, (t_j)) such that s∘f is the image of s₀ in M_X. *Relative framed objects* are defined as in 7.5, with relative framings.

(a) 7.5(a) and (b), 7.6 and 7.7 hold for 𝒞((R, P)/B), with relative framings and with N as in (P2). If S is a relative framed object, then S^(n) is obtained by adjoining units v_{i,j}, j ∈ N, and elements t_{i,j}, j ∈ N′. So 10.6(b) holds: Hⁱ(𝒞((R, P)/B), 𝓕) = Hⁱ(C(S, 𝓕)).

(b) Let P₀ and P satisfy (P1). Let B be framed by s₀, for the empty family of coordinates, and let S be a framed object of 𝒞(R, P) with framing (s, (t_j)). Then s∘f is a framing of S|₀, so it gives a map B → S|₀. With this map S is a relative framed object.

*Proof.* (a) *Sections.* As P^gp/P₀^gp is free, P^gp = P₀^gp ⊕ ⨁ ℤb_j. For X in the category let s: P^gp → M_X^gp be the homomorphism that is the image of s₀ on P₀^gp and sends b_j to any element over b_j. As in 7.5(a) it maps P into M_X. Two sections that extend the image of s₀ differ by a homomorphism v: P^gp/P₀^gp → 1 + I, which is a family (v_j)_{j ∈ N}. The homomorphism δ_log∘(s·v) from P^gp to (A_X, ∗) is 0 on P₀^gp, since s₀ is of rank one. So s·v is of rank one if and only if δ(v_j) = c_j v_j^p for all j ∈ N, with c_j as in 7.5(b). The rest of the proofs of 7.6 and 7.7 uses only these two facts, 7.1, 7.4 and base change along maps of prisms, which 𝒞((R, P)/B) has by 6.4(a).

(b) For Y in 𝒞((R, P)/B) a map g: S → Y in 𝒞(R, P) is the same as a framing (s′, (t_j′)) of Y, the image of that of S. It is a map in 𝒞((R, P)/B) if and only if the composite B → S|₀ → Y|₀ is the given map B → Y|₀. As B is framed, this is the case if and only if both maps send s₀ to the same section. For the first map this is s′∘f. So the condition says that (s′, (t_j′)) is a relative framing. ∎

*Example (semistable reduction).* Let P₀ = ℕ and B = (W⟦u⟧, (E)) with 1 ↦ u, over R₀ = 𝒪_K (7.9, item 1). Let R = 𝔖_R/E be a framed chart as in item 2 of 7.9, with T₁⋯T_m = u, P = ℕ^d and f(1) = e₁ + … + e_m. Then P^gp/P₀^gp = ℤ^d/ℤ(e₁ + … + e_m) is free with the basis e₂, …, e_d. By (b) S = 𝔖_R is a relative framed object. S^(1) is obtained from 𝔖_R by adjoining d − 1 units v₂, …, v_d ∈ 1 + (E) with δ(v_j) = 0. In S^(1) we have p₁(T_j) = v_jp₀(T_j) for j ≥ 2, and p₁(T₁) = (v₂⋯v_m)^{−1}p₀(T₁), so that p₁(u) = p₀(u). In the absolute site there are d units, and p₀(u) ≠ p₁(u).

**10.10 ✔ (base change).** Let B, B′ have the prisms (A, I) and (A′, I′), let R₀ = A/I and R₀′ = A′/I′, and let B → B′ be a map over a map R₀ → R₀′, where B′ is in 𝒞(R₀′, P₀). Put R′ = R ⊗_{R₀} R₀′. Let S be a relative framed object of 𝒞((R, P)/B) that is flat over B. Let S′ be the base change of S along A_S → A_{S′}, where A_{S′} is the completion of A_S ⊗_A A′.

(a) S′ is a relative framed object of 𝒞((R′, P)/B′), and S′^(n) is the base change of S^(n). So for all m

  A_{S′^(n)}/J^m = A_{S^(n)}/J^m ⊗_{A/J^m} A′/J^m,

and C(S′, 𝒪/J^m) = C(S, 𝒪/J^m) ⊗_{A/J^m} A′/J^m. All terms of C(S, 𝒪/J^m) are flat over A/J^m.

(b) If B → B′ is flat, then Hⁱ(𝒞((R′, P)/B′), 𝒪/J^m) = Hⁱ(𝒞((R, P)/B), 𝒪/J^m) ⊗_{A/J^m} A′/J^m.

More generally let 𝓜 be a crystal of 𝒪/J^m-modules on 𝒞((R, P)/B), and let 𝓜′(Y) = 𝓜(Y) for Y in 𝒞((R′, P)/B′), where Y is regarded as an object over B. Then C(S′, 𝓜′) = C(S, 𝓜) ⊗_{A/J^m} A′/J^m, and (b) holds for 𝓜 and 𝓜′.

*Proof.* (a) An object Y of 𝒞((R′, P)/B′) is an object of 𝒞((R, P)/B) with a factorization of B → Y|₀ through B′. Indeed the map R₀′ → A_Y/I_Y is given by A′ → A_Y, and with R → A_Y/I_Y it gives the map from R′. By 5.3(b) and 6.4(a) the maps S′ → Y in 𝒞((R′, P)/B′) are the maps S → Y in 𝒞((R, P)/B), so they are the relative framings of Y. In the same way the maps from the base change of S^(n) to Y are families of n + 1 maps S → Y, so this is S′^(n). The formula for the rings is 5.3(b), because S^(n) is flat over S by 7.6(e), so flat over B. For a crystal 𝓜 we have 𝓜′(S′^(n)) = 𝓜(S^(n)) ⊗ A_{S′^(n)}/J^m over A_{S^(n)}/J^m, and by the formula for the rings this is 𝓜(S^(n)) ⊗_{A/J^m} A′/J^m.

(b) By 5.1(a) A/J^m → A′/J^m is flat, and tensor products with flat modules commute with cohomology. ∎

*Remark.* For maps B → B′ that are not flat (a) is still an equality of complexes. It gives base change in the derived category if the complexes C(S, 𝒪/J^m) can be replaced by bounded complexes of flat modules. This is a consequence of the Hodge–Tate comparison, which describes the cohomology modulo I by differential forms and is not part of this section.

In the example of 10.9 S = 𝔖_R is flat over W⟦u⟧, since P′ is étale over W[T₁, …, T_m, T_{m+1}^±, …], which is free over W[u]. The base changes are the ones that appear in comparison theorems: along u ↦ 0 to (W, (p)) for the special fibre, and to A_inf for the geometric generic fibre.

### Tests, relation to the literature, Lean files

**10.11 (tests).**

1. *The identity.* For X → X the complex in (A2) is 𝓕(X) in all degrees ≥ −1 with the differentials id, 0, id, 0, …, which is exact. If the augmentation were left out, H⁰ would be 𝓕(X), as it should be by 10.7(a) for the category of the objects under X.
2. *Flat is not enough.* For the projection A × A → A, which is flat and not a cover, all Y^(n) are A, and 𝒪(X) → 𝒪(Y^(0)) is not injective.
3. *An initial object.* For a perfect ring k of characteristic p the prism (W(k), (p)) is initial in 𝒫(k). By 10.7(a) H⁰(𝒫(k), 𝒪) = W(k), and the higher groups vanish.
4. *A class that comes from the log structure.* Let k be a perfect field and 𝒞 = 𝒞(k, ℕ) the site of the log point, 1 ↦ 0. Let S be the framed object in item 5 of 7.9, with ring 𝔇 and t = py. In S^(1) we have p₁(s) = p₀(s)·v with v ∈ 1 + (p) and δ(v) = 0. Put λ = log(v)/p. This is an element of the ring of S^(1), because (pz)^r/(rp) = z^r·p^{r−1}/r with p^{r−1}/r ∈ ℤ_p tending to 0. The rings of the S^(n) are p-complete without p-torsion, as 𝔇 is and by 7.6(e). In S^(2) we have v₀₂ = v₀₁v₁₂, so λ is a cocycle. As δ(v) = 0, φ(v) = v^p and φ(λ) = pλ.
   *Claim:* cλ is not a coboundary for 0 ≠ c ∈ W(k). So H¹(𝒞(k, ℕ), 𝒪) contains a copy of W(k), while H¹(𝒫(k), 𝒪) = 0 by test 3.
   *Proof.* Let T be the ring given by 7.1 for (W(k), (p)), one index, a = 1 and F = 0, with the element v_T = 1 + pz, and let Y be the split object of 𝒞(k, ℕ) with ring T, α₀(1) = 0 and δ_log = 0. It has the two framings s_Y and s_Y·v_T, which give two maps g₀, g₁: S → Y and a map S^(1) → Y with v ↦ v_T. Both g₀ and g₁ send t to 0. So they send y = t/p to 0, and also all y^m/m!, because T has no p-torsion. Hence g₀ = g₁ on 𝔇. If cλ = p₁(h) − p₀(h) for some h ∈ 𝔇, then c·log(v_T)/p = g₁(h) − g₀(h) = 0. As c is a power of p times a unit, log(v_T) = 0. Then also log(v_T²) = 0, and v_T² = 1 + p(2z + pz²). For p odd log is injective on 1 + pT, and for p = 2 on 1 + 4T, by the exponential series. So v_T² = 1 and 2z + pz² = 0. For p odd this contradicts that z is part of a basis of T/p (7.1(b)). For p = 2 it says z + z² = 0. But φ(v_T) = v_T² gives φ(z) = 2z + 2z², so z² + 2δ(z) = 2z + 2z² and z² ∈ 2T. So z ∈ 2T, again a contradiction. ∎
   *With coefficients 𝒪̄.* The element z̄ with v = 1 + pz gives a class that is not zero in H¹(𝒞(k, ℕ), 𝒪̄), where 𝒪̄ = 𝒪/p. It is a cocycle because (1 + pz)(1 + pz′) = 1 + p(z + z′ + pzz′). If it were a coboundary, its image z̄ in T/p would be g₁(h̄) − g₀(h̄) = 0, which contradicts that z is part of a basis of T/p. This needs no logarithm and holds for all p. For p odd it is the reduction of λ modulo p.
   The same class appears in log crystalline cohomology as dlog t, and the equation φ(λ) = pλ is the relation Nφ = pφN for the monodromy operator.
5. *Absolute and relative.* In the example of 10.9 with m = d = 1 we have R = 𝒪_K, P = P₀ and N = ∅. So S = B is initial in the relative site, and there is no higher cohomology. In the absolute site S^(1) ≠ S by test 1 of 7.11.

**10.12 (relation to the literature).** For 𝒫(R/A) the complex C(S, 𝒪) is the Čech–Alexander complex of [BS, 4.17, 4.18], up to the choice of S. There S is the envelope of a free δ-algebra. Here S is framed, so that δ(t_j) = 0, and S^(n) has the explicit basis of 7.1. The vanishing in 10.4 is proved in [BS, 3.12] with derived completed tensor products; here it is a statement on modules, by 5.1. For log structures the complexes are those of [K1, 4.7], where S and its self-coproducts are log prismatic envelopes.

For formal schemes that are not affine 10.6(c) holds in the situation of 11.9, with the same proof.

*Not contained in this section:* the comparison with differential forms, crystalline and étale cohomology; finiteness; the products on Hⁱ(𝒞, 𝒪), which exist because C(S, 𝒪) is a cosimplicial ring; crystals on the complement of V(p, I).

In Lean, test 2 is proved for every prism A ≠ 0. Test 3 is proved for k = 𝔽_p, with H⁰(𝒫(𝔽_p), 𝒪) ≅ ℤ_p, and its second part for all crystals in vector bundles. Of test 4 the statement on 𝒪̄ is proved for k = 𝔽_p, together with H¹(𝒫(𝔽_p), 𝒪̄) = 0. The claim on cλ is on paper only. Test 1 is part of the proof of 10.7(a). Test 5 is proved for every chart with P = P₀, R = R₀ and P integral: the relative site has an initial object. So over the log point H¹(𝒞/B, 𝒪̄) = 0 for every B, while H¹(𝒞, 𝒪̄) ≠ 0 by test 4. Also proved: ℕ → ℕ², 1 ↦ e₁ + e₂, satisfies (P2) with one basis element and not with the empty family, multiplication by 2 on ℕ does not satisfy it for any family, and base change keeps initial objects.

**10.13 (Lean files).** Paths are relative to `LogPrismatic/LogPrismatic/`. All files are in the state "proved, not offered".

| File | Content | Roadmap of Tau Ceti |
|---|---|---|
| `Sites/LeftResolution.lean` | 10.2; no prisms | none (sheaf cohomology) |
| `Sites/{CechNerve,NerveBaseChange}.lean` | the objects Y^(n) and S^(n) and the complexes in 10.1; no prisms | [I], §1.8 |
| `Sites/{NerveResolution,NerveCohomology}.lean` | step 1 of 10.3, and 10.2 for these resolutions; no prisms | [I], §1.8 |
| `Sites/CechAcyclic.lean` | 10.3; no prisms | [I], §1.8 |
| `Sites/CoveringObject.lean` | 10.5; no prisms | [I], §1.8 |
| `Sites/{NerveLimit,NerveMilnor}.lean` | the limits in 10.4(b) and 10.7(b); no prisms | none (homological algebra) |
| `Sites/CechProperties.lean` | the general part of 10.6(d) and 10.7, cocycles in degree 1; no prisms | [I], §1.8 |
| `Crystal/{CechExact,ModuleQuotient}.lean` | 10.4 for crystals over any functor to rings; no prisms | [I], §§1.1, 1.2; [III], §7.4 |
| `Prismatic/Cohomology/Acyclic.lean` | 10.3 and 10.4 for prismatic sites | [I], §§1.1, 1.8 |
| `Prismatic/Cohomology/{Cech,Crystal}.lean` | 10.6 for every site with a Čech object, and 10.7 | [I], §1.8; [III], §7.4; [IV], §8.20 |
| `Prismatic/Cohomology/Log.lean` | 10.6 for 𝒞(R, P) and 𝒞(R, 𝓛) | [IV], §§8.18 to 8.20 |
| `Sites/LinearCech.lean` | the general part of 10.10(b): base change of Čech complexes of modules; no prisms | [I], §1.8 |
| `Log/RelativeGroupBasis.lean` | (P2) in 10.9; no prisms | none |
| `Prismatic/SiteUnder.lean` | the general part of 10.8: objects with a map from a fixed one; no log structures | [I], §1.1 |
| `Prismatic/Log/{RelativeSite,RelativeFraming}.lean` | 10.8, 10.9 | [IV], §§8.18 to 8.20 |
| `Prismatic/Log/RelativeBaseChange.lean` | 10.10(a) | [IV], §8.21 |
| `Prismatic/Cohomology/{Linear,RelativeBaseChange}.lean` | cohomology as a module over A/J^m; 10.10(b) | [I], §1.8; [IV], §8.21 |
| `Examples/{Cohomology,RelativeSite}.lean` | 10.11 | |

| Statement | Lean |
|---|---|
| 10.1 | `CechNerve`, `PushoutNerve`, `CoproductNerve`; the complexes `CechNerve.complex`, `PushoutNerve.IsResolution`; existence `PushoutNerve.exists_of_isPushout`, `IsCechObject.coproductNerve`; the topologies `IsCoverTopology`, `isCoverTopology_prismCover`; cohomology is `Sheaf.H` and `Ext` of Mathlib; the sheaf for a presheaf 𝓕 `SectionsIso`, `IsCoverAcyclic.toSheaf` |
| 10.2 | `ChainComplex.cocycleClass`, `ChainComplex.exists_cocycleClass_eq_iff`, `ChainComplex.cocycleClass_eq_zero_iff`, `ChainComplex.cocycleClass_zero_bijective` |
| 10.3 | `SectionsIso.subsingleton_ext`; step 1 `CechNerve.Augmentation.exactAt_freeComplex`, `PushoutNerve.augmentation`; for prismatic sites `IsCoverAcyclic`, `IsCoverAcyclic.isSheaf`, `IsCoverAcyclic.subsingleton_ext` |
| 10.4 | (a) `isCoverAcyclic_of_isCrystal_level`; (b) `PrismaticVectorBundle.isCoverAcyclic`; (c) `PrismaticVectorBundle.isCoverAcyclic_quotient_prismIdeal`; (d) `PrismaticVectorBundle.isCoverAcyclic_away`; the exactness `OModule.IsCrystal.isResolution`, `OModule.IsVectorBundle.isResolution`, `OModule.IsVectorBundle.isResolution_quotientBy`, `PushoutNerve.IsResolution.baseChange_away`; the limit `PushoutNerve.IsResolution.of_limit` |
| 10.5 | `IsCoveringObject`, `SectionsIso.cohomologyEquiv`, `SectionsIso.cohomologyEquiv_naturality` |
| 10.6 | `IsCechObject.cohomologyEquiv`; (a), (b) `ChartedLogPrism.IsFramed.cohomologyEquiv`; (c) `LogPrismOver.cohomologyEquiv`, with `LogPrismOver.exists_isCechObject_of_isFramed`; (d) `ChartedLogPrism.IsFramed.cohomologyEquivOfIsFramed`, `ChartedLogPrism.IsFramed.cohomologyEquivRestrict`, `ChartedLogPrism.IsFramed.cohomologyEquivOfIsClosedUnderFlat`, in general `IsCechObject.cohomologyEquivOfFunctor`, `IsCechObject.cohomologyEquivOfIsEquivalence` |
| 10.7 | (a) `IsCechObject.cohomologyZeroEquiv`, `CoproductNerve.d_zero_eq_zero_iff`, `IsCoverAcyclic.initialEquiv`, `IsCoverAcyclic.subsingleton_H_of_isInitial`; (b) `PrismaticVectorBundle.exists_map_eq`, `PrismaticVectorBundle.exists_connecting`; (c) `OModule.frobeniusAb`, `FCrystal.frobeniusAb`, `FCrystal.IsEffective.frobeniusAb`, `IsCechObject.cohomologyEquiv_naturality` |
| 10.8 | `ChartedLogPrism.restrict`, `RelativeLogPrism`, with the functor `RelativeLogPrism.toPrism`; products and pushouts `ChartedLogPrism.preservesFiniteProducts_restrict`, `HasFlatPushouts.comp_of_isOpfiberedInGroupoids`; covers `RelativeLogPrism.exists_isCover_isOrientable`; B initial `RelativeLogPrism.isEquivalence_toCharted` |
| 10.9 | (P2) `RelativeGroupBasis`, `RelativeGroupBasis.ofBasis`; sections `IsLiftChart.exists_section_extending`; `RelativeLogPrism.IsRelative`, `RelativeLogPrism.IsFramed`; (a) `RelativeLogPrism.exists_universalFraming`, `RelativeLogPrism.IsFramed.exists_coproduct_of_framing`, `RelativeLogPrism.IsFramed.isCechObject`, `RelativeLogPrism.IsFramed.cohomologyEquiv`; (b) `RelativeLogPrism.exists_isFramed` |
| 10.10 | `RelativeLogPrism.changeBase`, `RelativeLogPrism.IsBaseChange`, `RelativeLogPrism.IsBaseChange.existsUnique`, `RelativeLogPrism.exists_isBaseChange`; (a) `RelativeLogPrism.IsBaseChange.exists_isFramed`, `RelativeLogPrism.IsBaseChange.exists_coproductNerve`, `RelativeLogPrism.IsBaseChange.isPushout_level`, `RelativeLogPrism.isBaseChangeMap_cech`, `RelativeLogPrism.cechMap_d`, `RelativeLogPrism.isFlat_baseHom_coproductNerve`; (b) `RelativeLogPrism.exists_isBaseChangeMap_cohomology`, `RelativeLogPrism.IsFramed.exists_isBaseChangeMap_cohomology`, in general `ScalarAction.exists_isBaseChangeMap_homology` |
| 10.11 | test 4 `LogPoint.nontrivial_H_one`, with `CoproductNerve.d_one_eq_zero`, `CoproductNerve.not_exists_d_zero_eq` and `BoundedPrismCat.IsUniversalSolution.notMem_adicIdeal` |

Not formalized: in 10.8 the comparison of the case P₀ = P = {1} with 𝒫(R/A); in 10.9 the example and, as in 7.6(d), the explicit description of S^(n) for n ≥ 2; in 10.6(c) the description of the terms as products of the 𝓕(S_{i₀…i_n}); in 10.6(d) that the category of the transversal prisms with a principal ideal has the finite products that the theorem on subcategories assumes; the naturality of 10.5 in S; the remarks; the parts of the tests named at the end of 10.11.

Differences between Lean and the text. None of them weakens a statement that is marked ✔.

- *Čech complexes.* The objects Y^(n) and S^(n) are given by their universal property, as in `CechNerve`. So the theorems hold for every choice of them, and the other pushouts and coproducts need not exist.
- *10.3 and 10.5* are stated for a functor 𝓕 to the abelian groups in the universe of the rings and a sheaf with the same sections in the universe of the objects of the site (`SectionsIso`). Cohomology is that of the sheaf, and the complexes stay in the universe of the rings. In 10.3 the sheaf is given; that 𝓕 is a sheaf under (A1) and (A2) is proved for prismatic sites. Only the topology with finite covering families is used there.
- *10.4(c)* is proved for every family of compatible ideals I′ ⊆ A such that the rings A/I′ are complete. So it also holds for 𝓔/J^m𝓔.
- *10.7(b)* is stated without lim¹: compatible families of classes come from Hⁱ(𝒞, 𝓕), and there is a map from ∏ H^{i−1}(𝒞, 𝓕/J^m) whose image is the kernel of the map to the limit and whose kernel consists of the families (z_m − t(z_{m+1})).
- *10.6(d).* For subcategories 𝒟 Lean uses the topology with finite covering families and assumes that 𝒟 has finite products, which are those of prisms, instead of using the 𝒦-topology. For two charts of the same log structure it is proved for strict maps of charts, as in 6.11; two charts are compared through a third one.
- *10.9.* (P2) is used in the form that a homomorphism from P to a group is given by one on P₀ and by arbitrary values on the b_j, which are written as quotients of elements of P. `RelativeGroupBasis.ofBasis` proves this under (P2). Of P₀ and P only P has to be integral. The existence of universal framings and 7.6(a) are proved once, for changes of a section by homomorphisms P → Q → 1 + I, with Q = P in section 7 and Q = P^gp/P₀^gp here. The equivalences of 7.7 for the relative site are those for any Čech object, `IsCechObject.crystalEquivalence` and the two theorems after it.
- *10.10.* R₀ and R₀′ can be any rings with maps to A/I and A′/I′. Base changes are given by their universal property, so the statements hold for every choice. In (b) the cohomology of the sheaf 𝓜 is a module over A/J^m by the endomorphisms of 𝓜 (`ScalarAction.Cohomology`), because sheaf cohomology in Mathlib consists of abelian groups.

*Replacing parts of this section.* 10.2, 10.3, 10.5, the exactness in 10.4(a), the sequence in 10.7(b) and the base change of complexes in 10.10(b) are general and may appear in Tau Ceti or Mathlib in another form. The rest uses only their statements. Tau Ceti plans 10.4 for 𝒪 and 𝒪̄ in [I], §1.1, and has the beginning of (A2), the sheaf property, under review.

## 11. Formal schemes that are not affine, and the strict site of the literature

This is stage 9. In section 9 the base is Spf R for one complete ring R. Here it is a p-adic formal scheme X with a log structure. 11.1 to 11.14 are proved in Lean, except for a part of 11.11 that is named there; 11.15 is on paper only. The Lean names are in 11.17. The results are:

- the log site 𝒞(X, 𝓛) is defined for X with any log structure 𝓛, and for X = Spf R it is the site of section 9 (11.3). Its maps, pushouts and products are as in the affine case (11.5);
- crystals and F-crystals satisfy étale descent in X (11.6). So they can be computed on an affine open cover, for every p-adic formal scheme X (11.10). Nothing is assumed about the intersections of the members of the cover;
- if X is quasi-compact and has affine diagonal, for example if it is quasi-compact and separated, and if the members of an affine étale cover have framed objects, then crystals and F-crystals are modules with descent data as in 9.11 (11.9, 11.12). This contains the semistable case (11.15);
- the étale site of X is that of its special fibre (11.11), and log structures on it are the log structures used here (11.13);
- for a fine and saturated log structure, the strict site of [DLMS, 2.3] is a full subcategory of 𝒞(X, 𝓛), and it has the same crystals (11.14).

*The idea.* An object of the site involves X only through a map Spf(A/I) → X and the inverse image of the log structure on Spf(A/I). So X can be replaced by the functor T ↦ Hom(Spf T, X) on complete rings, and the log structure by its inverse images on all Spf T. Then no geometry is needed for the site and for descent (11.1 to 11.9). Geometry is needed only to show that formal schemes give such functors, with enough étale covers (11.10 to 11.13). There is also little new to prove about the site: the objects under a given object Z depend only on the ring A_Z/I_Z with its log structure, so section 9 applies to them (11.4).

References: [DLMS, §2.1], [K1, §3 and 4.6] and [IV, §8.20] for the site, [I, §1.0] for p-adic formal schemes and their étale sites, [ČK] K. Česnavičius, T. Koshikawa, *The A_inf-cohomology in the semistable case*, for the log structure of semistable formal schemes, and the Stacks project.

**Notation.** "Complete" means p-adically complete and separated, and E(T) is the étale site of Spf T, as in section 9. For T₁ in E(T) the site E(T₁) is the category of the objects of E(T) under T₁. For a bounded prism (A, I) we identify E(A, I) with E(A/I) by 9.2(d). So for a log structure 𝓜 on E(A, I) the log structure 𝓜̄ is one on Spf(A/I).

### The log site over a functor

**11.1 ✔ (functors on complete rings).** Let X be a functor from complete rings to sets. We think of t ∈ X(T) as a map Spf T → X. For a map f: T → T′ we write f(t), or t|T′, for the image of t in X(T′). Examples are Spf R: T ↦ Hom(R, T) for a complete ring R, and fibre products X′ ×_X X″: T ↦ X′(T) ×_{X(T)} X″(T). By Yoneda's lemma the maps of functors Spf T → X are the elements of X(T).

(a) X is *additive* if X(0) has one element and X(T₁ × T₂) → X(T₁) × X(T₂) is bijective for all T₁ and T₂. Spf R and fibre products of additive functors are additive.

(b) A map X′ → X is *étale locally surjective* if for every complete ring T and every t ∈ X(T) there are a covering map T → T′ in E(T) and an element t′ ∈ X′(T′) with image t|T′. If X₁ → X is any map, then X′ ×_X X₁ → X₁ is étale locally surjective too.

(c) The *disjoint union* ⊔ X_i of a family of additive functors, which may be infinite, sends T to the set of the families (e_i, t_i), where the e_i are orthogonal idempotents of T, almost all 0, with sum 1, and t_i ∈ X_i(e_iT). It is additive. A finite disjoint union of the Spf R_i is Spf ∏ R_i.

**11.2 (log structures on X; all except (b) ✔).** A *log structure* 𝓛 on X consists of

- a log structure 𝓛_t on Spf T for every complete ring T and t ∈ X(T),
- a strict homomorphism 𝓛_{f,t}: 𝓛_t → f_*𝓛_{f(t)} over 𝒪 → f_*𝒪 for every map f: T → T′,

such that 𝓛_{id,t} = id and 𝓛_{gf,t} = 𝓛_{g,f(t)} ∘ 𝓛_{f,t}. A homomorphism 𝓛 → 𝓛′ is a family of homomorphisms 𝓛_t → 𝓛′_t over 𝒪 that commute with these maps. For a map u: X′ → X the *pullback* 𝓛|X′ is the family t′ ↦ 𝓛_{u(t′)}. For composites of maps this is an equality, and no choice is made. The *trivial* log structure is the family 𝒪^×.

𝓛 is *integral* or *locally charted* if all 𝓛_t are.

(a) Let X = Spf R. Then 𝓛 ↦ 𝓛_{id_R} is an equivalence from log structures on the functor Spf R to log structures on Spf R in the sense of 9.3.

(b) If X′ → X is étale locally surjective, 𝓛 is integral, or locally charted, if and only if 𝓛|X′ is.

*Proof.* (a) *Fully faithful.* Every 𝓛_{ρ}, for ρ: R → T, is an inverse image of 𝓛_{id} along ρ. So for a homomorphism h: 𝓛_{id} → 𝓛′_{id} there is exactly one h_ρ: 𝓛_ρ → 𝓛′_ρ over 𝒪 that commutes with h and the maps 𝓛_{ρ,id} and 𝓛′_{ρ,id}. For f: T → T′ the two homomorphisms 𝓛_ρ → f_*𝓛′_{fρ} agree after composition with 𝓛_{ρ,id}, so they are equal by 9.3(b). *Essentially surjective.* Let 𝓛₀ be a log structure on Spf R. For every ρ choose an inverse image h_ρ: 𝓛₀ → ρ_*𝓛_ρ by 9.3(a), with h_{id} = id. For f: T → T′ the homomorphism h_{fρ} factors through exactly one homomorphism 𝓛_ρ → f_*𝓛_{fρ}, by 9.3(b), and this is strict. By uniqueness these maps are compatible with composition.

(b) Let t ∈ X(T) and T → T′ a covering map such that t|T′ comes from X′(T′). Then 𝓛_t|_{E(T′)} ≅ 𝓛_{t|T′}, by 9.3(d). Both properties can be checked on a cover. ∎

In (a) the choice of inverse images is made once, and afterwards pullbacks are equalities. This is why the definition uses families.

**11.3 ✔ (the site).** Let X be a functor on complete rings with a log structure 𝓛. An object of 𝒞(X, 𝓛) is Z = (A, I, ρ, 𝓜, σ), where

- (A, I) is a bounded prism and ρ ∈ X(A/I);
- 𝓜 is an integral log structure on (E(A, I), 𝒪) with a δ_log-structure;
- σ: 𝓛_ρ → 𝓜̄ is an isomorphism of log structures on Spf(A/I).

A map Z → Z′ is a pair of a map of prisms g: (A, I) → (A′, I′) with ḡ(ρ) = ρ′ and a homomorphism h: 𝓜 → g_*𝓜′ over 𝒪 → g_*𝒪 that is compatible with δ_log, such that h̄ ∘ σ = σ′ ∘ 𝓛_{ḡ,ρ}. Here ḡ: A/I → A′/I′ is the reduction of g.

Let 𝒫(X) be the category of the pairs of a bounded prism (A, I) and an element ρ ∈ X(A/I). Its opposite is the prismatic site of X. Let U: 𝒞(X, 𝓛) → 𝒫(X) be the functor Z ↦ (A, I, ρ).

*The affine case.* For X = Spf R the category 𝒞(X, 𝓛) is isomorphic to the category 𝒞(R, 𝓛_{id}) of 9.6. Indeed 𝓛_{ρ,id} is strict. So the homomorphisms σ: 𝓛_ρ → 𝓜̄ over 𝒪 are the homomorphisms σ̃: 𝓛_{id} → ρ_*𝓜̄ over ρ, and σ is an isomorphism if and only if σ̃ is strict. The conditions on maps agree by the uniqueness in 9.3(b).

**11.4 ✔ (lemma: change of X, and the objects under an object).** (a) Let X′ → X be a map. Then 𝒞(X′, 𝓛|X′) is the category of the pairs of an object Z of 𝒞(X, 𝓛) and an element z of X′(A_Z/I_Z) with image ρ_Z. The maps (Z, z) → (Y, y) are the maps k: Z → Y in 𝒞(X, 𝓛) whose reduction sends z to y.

(b) Let Z be an object of 𝒞(X, 𝓛) and T = A_Z/I_Z. Regard ρ_Z as a map Spf T → X, and let 𝓛_Z be the pullback of 𝓛 to Spf T. Then Z, with id_T, is an object of 𝒞(Spf T, 𝓛_Z), and the functor 𝒞(Spf T, 𝓛_Z) → 𝒞(X, 𝓛) induces an isomorphism between the categories of the objects under Z.

*Proof.* (a) This is the definition, because (𝓛|X′)_{ρ′} = 𝓛_ρ if ρ′ has image ρ.

(b) By (a) an object of 𝒞(Spf T, 𝓛_Z) is a pair of an object Y of 𝒞(X, 𝓛) and a map y: T → A_Y/I_Y with y(ρ_Z) = ρ_Y. A map k: Z → Y in 𝒞(X, 𝓛) is a map (Z, id_T) → (Y, y) if and only if y is the reduction of k, and the reduction of k satisfies y(ρ_Z) = ρ_Y. So y is determined by k. In the same way a map Y → Y′ under Z is compatible with y and y′. ∎

So statements on maps out of an object, and on pushouts, follow from section 9 for Spf T.

**11.5 ✔ (theorem; the analogue of 9.7(b) and 9.8).** (a) All maps in 𝒞(X, 𝓛) are strict, and (g, h) is an isomorphism if and only if g is one.

(b) *(base change)* For Z in 𝒞(X, 𝓛) and a map g: U(Z) → V in 𝒫(X) there is a map Z → Z_V over g with U(Z_V) = V, and it has the universal property of 9.8(b).

(c) 𝒞(X, 𝓛) has pushouts along maps that are flat on prisms, and U preserves them.

(d) If X is additive, 𝒞(X, 𝓛) has finite products, U preserves them, and their projections are epimorphisms.

(e) If 𝓛 is trivial, U is an equivalence.

So (C1) and (C2) of 5.7 hold for the class of all covers. If X is additive, the results 5.5(b), 5.5(c), 5.7, 5.9 and 5.11 hold for 𝒞(X, 𝓛) and all covers.

*Proof.* (a) and (c) are statements on the category of the objects under one object Z. So they follow from 11.4(b) and 9.8 for Spf T and 𝓛_Z, with T = A_Z/I_Z. (b) The map g makes V an object of 𝒫(Spf T), and 9.8(b) gives Z → Z_V. Let k: V → U(Y) be a map in 𝒫(X). The reduction of kg makes Y an object of 𝒞(Spf T, 𝓛_Z). By 11.4(a) the maps Z → Y over kg and Z_V → Y over k are the same in this category and in 𝒞(X, 𝓛). So the universal property is that of 9.8(b).

(d) Let Z₁, …, Z_m be objects, A = ∏ A_i, I = ∏ I_i and T = A/I = ∏ A_i/I_i. As X is additive, there is exactly one ρ ∈ X(T) with the components ρ_i. So the Z_i are objects of 𝒞(Spf T, 𝓛_ρ) for the projections of T, where 𝓛_ρ also denotes the pullback of 𝓛 along ρ. Let Z be their product there, by 9.8(c). Its log structure is B ↦ ∏ 𝓜_i(B_i), with σ and δ_log in every component. Let W be an object of 𝒞(X, 𝓛) with maps k_i: W → Z_i, and g: A_W → A the map with the components of the k_i. Then ḡ(ρ_W) = ρ, because both have the components ρ_i. So Z with ḡ, and the Z_i with the reductions of the k_i, are objects of 𝒞(Spf T_W, 𝓛_W) for T_W = A_W/I_W. By its construction Z is the product of the Z_i there as well. A map W → Z in 𝒞(X, 𝓛) with components k_i has the map of rings g, so by 11.4(a) it is a map in 𝒞(Spf T_W, 𝓛_W). Hence there is exactly one. For m = 0 the zero prism with the element of X(0) is the final object. The projections are epimorphisms by the proof of 9.8(c).

(e) *Fully faithful:* let Z and Y be objects and g: U(Z) → U(Y) a map. The reduction of g makes Y an object of 𝒞(Spf T, 𝒪^×) for T = A_Z/I_Z. So by 11.4(a) and 9.7(b) there is exactly one map Z → Y over g. *Essentially surjective:* let (A, I, ρ) be in 𝒫(X). By 9.7(b) for Spf(A/I) there is an object of 𝒞(Spf(A/I), 𝒪^×) over (A, I, id), and its image in 𝒞(X, 𝒪^×) lies over (A, I, ρ). ∎

**11.6 ✔ (theorem: étale descent in X).** Let u: X′ → X be étale locally surjective, X″ = X′ ×_X X′ and X‴ = X′ ×_X X′ ×_X X′, and let 𝓛′, 𝓛″, 𝓛‴ be the pullbacks of 𝓛. Then crystals on 𝒞(X, 𝓛) are equivalent to crystals 𝓕′ on 𝒞(X′, 𝓛′) with an isomorphism ε: q₀^*𝓕′ ≅ q₁^*𝓕′ on 𝒞(X″, 𝓛″) that satisfies the cocycle condition on 𝒞(X‴, 𝓛‴). This holds for modules over Z ↦ A_Z/J_Zⁿ, for vector bundles and for F-crystals.

*Proof.* For Z in 𝒞(X, 𝓛) let F(Z) ⊆ X′(A_Z/I_Z) be the set of the elements with image ρ_Z. By 11.4(a) 𝒞(X, 𝓛)_F, 𝒞(X, 𝓛)_{F×F} and 𝒞(X, 𝓛)_{F×F×F} are the categories 𝒞(X′, 𝓛′), 𝒞(X″, 𝓛″) and 𝒞(X‴, 𝓛‴). Let 𝒦 be the class of all covers. (C1) and (C2) hold by 11.5. For (C3′) let Z be an object and T = A_Z/I_Z. There are a covering map T → T′ in E(T) and an element of X′(T′) over ρ_Z|T′. By 9.2(d) T′ = B/IB for an object B of E(A_Z, I_Z), and A_Z → B is a cover. So F is not empty for the base change of Z along A_Z → B. Now 9.1 applies. ∎

As 𝓛″ is the pullback of 𝓛, it is the pullback of 𝓛′ along both projections, and these are equal. So no isomorphism between the two inverse images appears in the theorem. If 𝓛′ has a chart, the two projections give two charts of 𝓛″, as after 9.9.

For the trivial log structure, 11.6 and 11.5(e) are étale descent for crystals and F-crystals on the prismatic site of X.

**11.7 ✔ (disjoint unions).** Let X = ⊔ X_i for additive functors X_i, 𝓛 a log structure on X and 𝓛_i its pullback to X_i. Then a crystal on 𝒞(X, 𝓛) is the same as a family of crystals on the 𝒞(X_i, 𝓛_i), for the three kinds of crystals in 11.6.

*Proof.* Let Z be in 𝒞(X, 𝓛), T = A_Z/I_Z, and let (e_i, t_i) be the element ρ_Z. The e_iT are étale over T, and T is the product of finitely many of them. By 9.2(d) they are the reductions of objects A_i of E(A_Z, I_Z), and A_Z = ∏ A_i. Let Z_i be the base change of Z to A_i. It is an object of 𝒞(X_i, 𝓛_i). A map Z → Y sends the idempotents of ρ_Z to those of ρ_Y, so it induces maps Z_i → Y_i.

A module N over ∏ A_i is the product of the modules N ⊗ A_i. So for a crystal 𝓕 we have 𝓕(Z) = ∏ 𝓕(Z_i), and 𝓕 is determined by its restrictions to the 𝒞(X_i, 𝓛_i). Conversely, for crystals 𝓕_i on the 𝒞(X_i, 𝓛_i) let 𝓕(Z) = ∏ 𝓕_i(Z_i). Only finitely many factors are not 0. This is a crystal with the given restrictions. Morphisms, vector bundles and Frobenius structures are treated in the same way. ∎

**11.8 ✔ (objects with a chart on A).** Let 𝓛 be locally charted and let 𝒞_ch(X, 𝓛) be the full subcategory of the Z for which 𝓜_Z has a chart M → 𝓜_Z(A_Z) for some integral monoid M. Restriction to 𝒞_ch(X, 𝓛) is an equivalence for the three kinds of crystals in 11.6.

*Proof.* Let Z → Y be a map with Z in 𝒞_ch(X, 𝓛). As it is strict, Y is in 𝒞_ch(X, 𝓛) by 9.3(c). Let Z be any object and T = A_Z/I_Z. The log structure of 𝓛_Z on Spf T is locally charted. So by the proof of 9.10(a), for the object Z of 𝒞(Spf T, 𝓛_Z), there is a cover Z → Z′ with Z′ in 𝒞_ch. Now special case 1 of 9.1 applies. ∎

**11.9 ✔ (framed objects on pieces).** A map v: Spf R₁ → X is *affine étale* if for every T and t ∈ X(T) there is an object T₁ of E(T) with Spf T ×_X Spf R₁ ≅ Spf T₁ over Spf T. Maps v_i: Spf R_i → X, i = 1, …, m, form an *affine étale cover* if all of them are affine étale and the T → T_i form a covering family for every t ∈ X(T).

Let X be additive, let (v_i) be an affine étale cover, and let 𝓛_i be the pullback of 𝓛 to Spf R_i. For indices i₀, …, i_n let R_{i₀…i_n} be the complete ring with Spf R_{i₀…i_n} = Spf R_{i₀} ×_X … ×_X Spf R_{i_n}. It exists by induction on n, and it is étale over every R_{i_k}. For every i let S_i be a Čech object of 𝒞(Spf R_i, 𝓛_i), in the sense of the proof of 9.11; for example 𝓛_i has a chart P_i with (P1), and S_i is framed for it and a family of elements of R_i. Then 9.11 holds for 𝒞(X, 𝓛) in place of 𝒞(R, 𝓛):

(a) S = ∏ S_i is a Čech object of 𝒞(X, 𝓛). In particular every Z has a cover Z → C with a map S → C.

(b) The coproducts S_{i₀…i_n} = S_{i₀} ⊔ … ⊔ S_{i_n} exist in 𝒞(X, 𝓛), and S_{i₀…i_n} lies over R_{i₀…i_n}. The coproduct S^(n) of n + 1 copies of S is ∏ S_{i₀…i_n}, over all (i₀, …, i_n).

(c) A crystal in vector bundles on 𝒞(X, 𝓛) is the same as a family of finite projective modules N_i over the rings A_{S_i} with isomorphisms ε_{ij} over the rings of the S_{ij} that satisfy ε_{jk}ε_{ij} = ε_{ik} over the rings of the S_{ijk}. For F-crystals there are in addition isomorphisms Φ_i: φ^*N_i[1/I] ≅ N_i[1/I] that are compatible with the ε_{ij}. For modules over Z ↦ A_Z/J_Zⁿ the N_i are modules over A_{S_i}/Jⁿ.

*Proof.* The proof of 9.11 uses the base R in two places.

*Step 1 there.* For Y in 𝒞(X, 𝓛) let T = A_Y/I_Y. Let T_i be the object of E(T) with Spf T_i = Spf T ×_X Spf R_i, for ρ_Y. By 9.2(d) it comes from an object B_i of E(A_Y, I_Y). Let Y_i be the base change of Y to B_i. The projection to Spf R_i makes it an object of 𝒞(Spf R_i, 𝓛_i), by 11.4(a). Let (Z, z) be in 𝒞(Spf R_i, 𝓛_i), with z: R_i → A_Z/I_Z. A map k: Y → Z in 𝒞(X, 𝓛) gives a map T → A_Z/I_Z that sends ρ_Y to ρ_Z, and ρ_Z is also the image of z. So k and z define exactly one map T_i → A_Z/I_Z, that is, exactly one map B_i → A_Z over A_Y. With 11.5(b) we get: the maps Y_i → (Z, z) in 𝒞(Spf R_i, 𝓛_i) are the maps Y → Z in 𝒞(X, 𝓛).

*Step 3 there.* If Z is an object with a map from S = ∏ S_i, then the idempotents of ∏ A_{S_i} decompose A_Z, and Z is the product of its base changes Z_i to the factors, by 11.5(d). The map Y → ∏ Y_i is a cover, because the T → T_i form a covering family.

With these two changes steps 1 to 4 hold, with 11.5 in place of 9.8. In (b) an object with maps from S_{i₀}, …, S_{i_n} has maps from the R_{i_k} to A_Z/I_Z that give the same element of X(A_Z/I_Z), so it lies over R_{i₀…i_n}. ∎

So the results on cohomology in section 10 hold for 𝒞(X, 𝓛) if X is additive. In the situation of 11.9 the groups Hⁱ(𝒞(X, 𝓛), 𝓕), for 𝓕 as in 10.4, are the cohomology of the complex with the term ∏ 𝓕(S_{i₀…i_n}) in degree n, as in 10.6(c). The proof there uses only that S is a Čech object.

### p-adic formal schemes

**11.10 ✔ (formal schemes as functors).** A *p-adic formal scheme* X is a formal scheme that is covered by open subsets isomorphic to Spf R for complete rings R, with the p-adic topology. We also write X for the functor T ↦ Hom(Spf T, X). For X = Spf R it is the functor Spf R of 11.1, because every ring map R → T is continuous. The formal scheme X is arbitrary here: its rings need not have bounded p-power torsion.

(a) The functor X is additive, and the functor of a disjoint union of p-adic formal schemes is the disjoint union of their functors.

(b) Let (X_i) be an open cover of X, finite or not. Then ⊔ X_i → X is étale locally surjective.

(c) So for every log structure 𝓛 on X a crystal on 𝒞(X, 𝓛) is the same as a family of crystals 𝓕_i on the 𝒞(X_i, 𝓛|X_i) with isomorphisms ε_{ij}: 𝓕_i ≅ 𝓕_j on 𝒞(X_i ∩ X_j, 𝓛|X_i∩X_j) such that ε_{jk}ε_{ij} = ε_{ik} on 𝒞(X_i ∩ X_j ∩ X_k, 𝓛|X_i∩X_j∩X_k). This holds for the three kinds of crystals in 11.6.

*Proof.* (a) The space Spf(T₁ × T₂) is the disjoint union of Spf T₁ and Spf T₂. A map from Spf T to ⊔ X_i is a decomposition of Spf T into open and closed subsets U_i with maps U_i → X_i. As Spf T is quasi-compact, almost all U_i are empty. The decompositions of this kind correspond to families of idempotents of T/p, and these lift uniquely to T.

(b) Let t: Spf T → X be a map. The sets t^{−1}(X_i) are an open cover of Spf T. So there are f_1, …, f_r ∈ T that generate the unit ideal of T/p such that t maps each D(f_j) = Spf T_j into some X_{i(j)}. Here T_j is the completion of T[1/f_j]. It is in E(T), and T → T′ = ∏ T_j is a covering map. By (a) the maps Spf T_j → X_{i(j)} define a map Spf T′ → ⊔ X_i that lifts t|T′.

(c) The fibre product of ⊔ X_i with itself over X is ⊔_{i,j} X_i ∩ X_j, and similarly for three factors. So this is 11.6 and 11.7. ∎

If the X_i are affine, 𝓕_i is a crystal as in section 9. The X_i ∩ X_j need not be affine. Then (c) can be applied to an affine open cover of X_i ∩ X_j. The intersections of its members are affine, because they lie in the affine formal scheme X_i. So in the end only affine bases occur.

**11.11 (the étale site of X; (b) and (c) ✔ for sheaves, (d) ✔).** This subsection mentions neither prisms nor log structures. For a p-adic formal scheme X let X_n = X ⊗ ℤ/pⁿ be the scheme with the space of X and the structure sheaf 𝒪_X/pⁿ. For X = Spf R it is Spec R/pⁿ. We call X_1 the *special fibre*. We use the following facts.

- (F1) X ↦ (X_n)_n is an equivalence from p-adic formal schemes to systems of schemes X_n over ℤ/pⁿ with isomorphisms X_{n+1} ⊗ ℤ/pⁿ ≅ X_n. X is affine if and only if X_1 is.
- (F2) Fibre products of p-adic formal schemes exist, and (Y ×_X Z)_n = Y_n ×_{X_n} Z_n.

*Proof.* (F1) The closed immersions X_n → X_{n+1} are thickenings. If X_1 is affine, all X_n are affine [Stacks, Tag 06AD], X_n = Spec R_n with R_{n+1}/pⁿ = R_n. Then R = lim R_n is complete with R/pⁿ = R_n [Stacks, Tag 09B8]. The space of X_1 with the sheaf lim 𝒪_{X_n} is Spf R, because both have the sections lim (R_n)_f on D(f). For a general system apply this to the affine open subsets of X_1. A map between affine p-adic formal schemes is a ring map R → S, and this is a compatible family of ring maps R/pⁿ → S/pⁿ. The general case follows by gluing. (F2) The fibre products of the schemes form a system as in (F1), and they have the universal property by (F1). ∎

A map Y → X of p-adic formal schemes is *étale* if Y_n → X_n is étale for all n. It is not enough to require this for n = 1, see test 2 of 11.16. Let X_ét be the category of the étale Y → X, with the jointly surjective families as coverings.

(a) Let Y → X be étale and Z → X any map of p-adic formal schemes. Then the maps Z → Y over X are the maps Z_1 → Y_1 over X_1.

(b) Y ↦ Y_1 is an equivalence from X_ét to the étale site of the scheme X_1. It preserves and reflects coverings, and it preserves fibre products.

(c) Let E(X) be the full subcategory of the affine objects of X_ét, with finite coverings. It is essentially small. An object is a complete ring S with an element s ∈ X(S) such that s: Spf S → X is étale. We write the maps as maps of rings, as for E(R). For X = Spf R this is the site E(R) of 9.2, and for (S, s) in E(X) the objects under (S, s) form the site E(S). Restriction to E(X) is an equivalence from sheaves on X_ét to sheaves on E(X).

(d) If (X_i → X) is a covering in X_ét, then ⊔ X_i → X is étale locally surjective.

*Proof.* (a) By (F1) a map Z → Y over X is a compatible family of maps Z_n → Y_n over X_n. A map Z_n → Y_n over X_n is a map Z_n → Y_{n+1} over X_{n+1}. As Y_{n+1} → X_{n+1} is étale and Z_n → Z_{n+1} is a thickening with an ideal of square zero for n ≥ 1, it extends to exactly one map Z_{n+1} → Y_{n+1} over X_{n+1}. So the family is determined by the map Z_1 → Y_1, and every such map occurs.

(b) The functor is fully faithful by (a). Let Ȳ be étale over X_1. For every n the base change from étale X_{n+1}-schemes to étale X_n-schemes is an equivalence [Stacks, Tag 039R]. So there are étale X_n-schemes Y_n with Y_{n+1} ⊗ ℤ/pⁿ ≅ Y_n and Y_1 = Ȳ. By (F1) they come from a p-adic formal scheme Y, which is étale over X. A covering is a statement on the underlying spaces, and the statement on fibre products is (F2).

(c) *The objects.* For X = Spf R an affine object of X_ét is Spf S for a complete R-algebra S such that all S/pⁿ are étale over R/pⁿ. This is the definition of E(R). A finite family S → S_i is covering if and only if S/p → ∏ S_i/p is faithfully flat, because this map is flat. A map between étale X-schemes is étale, so a map (S, s) → (S₁, s₁) in E(X) makes S₁ an object of E(S), and conversely. *Sheaves.* Every object of X_ét has a covering by affine ones. Étale maps are open and affine formal schemes are quasi-compact, so every covering of an affine object has a finite refinement by affine ones. If Spf S₁ and Spf S₂ are over Spf S, their fibre product over Spf S is affine. So the claim is the comparison lemma [Stacks, Tag 03A0].

(d) Let t: Spf T → X. By (F2) the Spf T ×_X X_i are étale over Spf T, and they cover it. By the last argument there are finitely many affine open subsets Spf T_j of the Spf T ×_X X_i that cover Spf T. So T → ∏ T_j is a covering map in E(T), and the projections Spf T_j → X_{i(j)} give the lift. ∎

So 11.6 applies to étale covers of X, and (c) of 11.10 holds for them with fibre products in place of intersections.

*In Lean* only E(X) is constructed, and not X_ét. An étale point is an s: Spf S → X such that s_1 is étale and (a) holds for s and for all affine Z. This is the same as étale: by (b) there is an étale Y → X with Y_1 = (Spf S)_1 over X_1, and by (a) for both they are isomorphic over X. By the definition s ↦ s_1 is fully faithful. That every affine étale X_1-scheme is s_1 for some s, which is a part of (b), is not proved in Lean. Instead it is proved that X_1 has a basis of such s_1: locally X is Spf R, where 9.2(b) lifts étale algebras. This suffices for the two statements that are used later. Sheaves on E(X) are the same as sheaves on the small étale site of the scheme X_1, which is (b) and (c) together, and every point Spf T → X factors through étale points, étale locally on T, which gives (d).

*Remark.* The same proofs work for the formal scheme Spf A of a bounded prism, with the ideals J_Aⁿ in place of (pⁿ). So E(A, I) is the site of the affine étale formal schemes over Spf A, and its sheaves are the sheaves on the étale site of Spf A. This was used in 8.10(b).

**11.12 ✔ (affine étale covers).** We say that X has *affine diagonal* if Spf T ×_X Spf S is affine for all complete rings T and S with maps to X.

(a) X has affine diagonal if the scheme X_1 has, so in particular if X_1 is separated.

(b) If X has affine diagonal, every étale map Spf R₁ → X is affine étale in the sense of 11.9.

(c) If X is also quasi-compact, every covering in X_ét has a refinement that is an affine étale cover in the sense of 11.9.

*Proof.* (a) (Spf T ×_X Spf S)_1 is a fibre product of affine schemes over X_1 by (F2), so it is affine. Now apply (F1). (b) Spf T ×_X Spf R₁ is affine and étale over Spf T. So it is Spf T₁ for an object T₁ of E(T). (c) As in the proof of 11.11(c), the covering has a finite refinement by affine objects Spf R_i. For t ∈ X(T) the Spf T ×_X Spf R_i cover Spf T. ∎

### Log structures on the étale site, and the strict site

**11.13 ✔ (theorem).** Let X be a p-adic formal scheme. A log structure on X_ét is a sheaf of monoids M on X_ét with a homomorphism α: M → (𝒪, ·) whose values are log rings. By 11.11(c) it can be given on E(X). For a log structure 𝓛 in the sense of 11.2 and (S, s) in E(X) let

  M_𝓛(S, s) = 𝓛_s(S).

Then 𝓛 ↦ M_𝓛 is an equivalence from log structures on X in the sense of 11.2 to log structures on X_ét. If M corresponds to 𝓛 and t: Spf T → X is a map, 𝓛_t is the inverse image t^*M. If M is integral, so is 𝓛. If étale locally on X it has charts by integral monoids, then 𝓛 is locally charted.

*Proof.* *M_𝓛 is a log structure.* A map (S, s) → (S₁, s₁) in E(X) gives 𝓛_s(S) → 𝓛_{s₁}(S₁), and these maps are compatible. Let (S, s) be fixed. By 9.3(d) the log structures 𝓛_s|_{E(S₁)} and 𝓛_{s₁} are isomorphic for all S₁ in E(S), compatibly with the maps. So on E(S) the functor M_𝓛 is 𝓛_s, and it satisfies the sheaf condition for the coverings of S.

*The family of a log structure M on E(X).* Let t ∈ X(T). For T₁ in E(T) let N_t(T₁) be the colimit of the monoids M(S, s) over all (S, s) in E(X) with a ring map a: S → T₁ such that a(s) = t|T₁. With M(S, s) → S → T₁ this is a prelog structure on E(T). Let t^*M be the associated log structure. By 8.5(b), for a log structure 𝓝 on E(T),

(1) a homomorphism t^*M → 𝓝 over 𝒪 is a family of homomorphisms n_a: M(S, s) → 𝓝(T₁) over the maps a: S → T₁ with a(s) = t|T₁, compatible with the maps in E(X) and in E(T).

For f: T → T′ and T₁ → T₁′ over f the identity of M(S, s) induces N_t(T₁) → N_{f(t)}(T₁′). So we get homomorphisms t^*M → f_*(f(t))^*M, compatible with composition.

*They are strict.* Let t′ = f(t), and let 𝓝 be a log structure on E(T′). We have to show that every homomorphism t^*M → f_*𝓝 over 𝒪 → f_*𝒪 factors through exactly one homomorphism t′^*M → 𝓝 over 𝒪. By (1), and by (1) for the log structure f^♭𝓝 in the proof of 9.3(b), the first homomorphisms are the families m_{a,b}: M(S, s) → 𝓝(T₁′) over the pairs of a map a: S → T₁ with T₁ in E(T) and a(s) = t|T₁, and a map b: T₁ → T₁′ over f with T₁′ in E(T′). The second ones are the families n_c for the maps c: S → T₁′ with c(s) = t′|T₁′. The family n_c induces m_{a,b} = n_{ba}.

(2) Let c: S → T₁′ with c(s) = t′|T₁′. Let Q = Spf T ×_X Spf S. It is étale over Spf T, and c gives a map q: Spf T₁′ → Q over f. Cover Q by affine open subsets. As in the proof of 11.10(b), there is a covering family T₁′ → T₁′_k such that q maps Spf T₁′_k into one of them, say Spf T_k. Then T_k is in E(T), and S → T₁′ → T₁′_k is the composite of S → T_k and a map T_k → T₁′_k over f. So every c is étale locally of the form ba.

(3) The homomorphism m_{a,b} depends only on ba. Let a: S → T₁, b: T₁ → T₁′ and a₁: S → T₂, b₁: T₂ → T₁′ with ba = b₁a₁. Then a and a₁ give maps from Spf T₁ and Spf T₂ to Q over Spf T, and the composites with b and b₁ are the same map Spf T₁′ → Q. So we have a map Spf T₁′ → Spf T₁ ×_Q Spf T₂, and the target is étale over Spf T. As in (2) there is a covering family T₁′ → T₁′_k such that T₁ → T₁′ → T₁′_k and T₂ → T₁′ → T₁′_k factor through maps to one object T₃ of E(T) for which the two maps S → T₁ → T₃ and S → T₂ → T₃ are equal. By the compatibility of the family, m_{a,b} and m_{a₁,b₁} have the same image in every 𝓝(T₁′_k). So they are equal.

By (2) and the sheaf property of 𝓝 a family n_c is determined by the m_{a,b}. Conversely let m_{a,b} be given. For c as in (2) the homomorphisms M(S, s) → 𝓝(T₁′_k) given by m agree on the pushouts of T₁′_k and T₁′_l over T₁′, by (3). So they come from exactly one homomorphism n_c: M(S, s) → 𝓝(T₁′). By (3) it does not depend on the covering family, and n_{ba} = m_{a,b}. The n_c are compatible, because this can be checked étale locally, where it is the compatibility of the m_{a,b}.

So the family t ↦ t^*M is a log structure on X in the sense of 11.2.

*From M to M.* Let (S₀, s₀) be in E(X) and t = s₀, T = S₀. For T₁ in E(S₀) the pair (T₁, s₀|T₁) is in E(X), and with the identity of T₁ it is a final object of the index category of the colimit. So N_{s₀} is the restriction of M to E(S₀). This is a log structure, hence s₀^*M = M|_{E(S₀)}, and the log structure on E(X) that belongs to the family is M.

*From 𝓛 to 𝓛.* Let M = M_𝓛 and t ∈ X(T). For a: S → T₁ with a(s) = t|T₁ let n_a be the composite M(S, s) = 𝓛_s(S) → 𝓛_{t|T₁}(T₁) = 𝓛_t(T₁). By (1) this is a homomorphism t^*M → 𝓛_t. These homomorphisms are compatible for all t. They are isomorphisms for t = s with (S, s) in E(X). For general t there are, by 11.10(b) for an affine open cover of X, a covering map T → T′ = ∏ T_j, objects (S_j, s_j) of E(X) and maps a_j: S_j → T_j with a_j(s_j) = t|T_j. Both families have strict maps, so over T_j both sides are inverse images of their values at s_j. Hence t^*M → 𝓛_t is an isomorphism over every T_j, and so it is an isomorphism.

These isomorphisms are natural in M and in 𝓛, so the functors are inverse equivalences.

*The last claims.* The restriction of 𝓛_t to T_j is the inverse image of 𝓛_{s_j} = M|_{E(S_j)}. So if M is integral, 𝓛_t is integral by 9.3(f). If M has charts by integral monoids étale locally, we can choose the S_j such that M|_{E(S_j)} has such a chart, by 11.11(d) in place of 11.10(b), and 𝓛_t has a chart over T_j by 9.3(c). ∎

*Remark.* So for a p-adic formal scheme X with a log structure M_X on X_ét the site 𝒞(X, M_X) has the following description: an object is a bounded prism (A, I) with a map ρ: Spf(A/I) → X, an integral log structure 𝓜 with δ_log, and an isomorphism ρ^*M_X ≅ 𝓜̄. The family 𝓛 is a way to choose all inverse images ρ^*M_X at once.

**11.14 ✔ (theorem: comparison with [DLMS, 2.3]).** Let X be a p-adic formal scheme with bounded p-power torsion, M_X a fine and saturated log structure on X_ét, and 𝓛 the corresponding log structure in the sense of 11.2. Then the opposite of 𝒞_ch(X, 𝓛) is the strict site (X, M_X)^str of [DLMS, 2.3]. So (F-)crystals on (X, M_X)^str are (F-)crystals on 𝒞(X, 𝓛), and 11.6, 11.9 and 11.10(c) apply to them.

*Proof.* An object of the strict site is a log prism (A, I, M_{Spf A}) in the sense of [K1, 3.3] such that M_{Spf A} is saturated, with a strict map from (Spf(A/I), M_{Spf(A/I)}) to (X, M_X) that has a saturated chart étale locally. Here M_{Spf(A/I)} is the inverse image of M_{Spf A}. We compare the conditions.

- *The log structures* M_{Spf A} are sheaves on the étale site of Spf A. By the remark in 11.11 they are log structures 𝓜 on E(A, I), and M_{Spf(A/I)} is 𝓜̄ by 8.6. If 𝓜 is saturated, it is integral.
- *The map to X* is a map ρ: Spf(A/I) → X, that is an element ρ ∈ X(A/I), with a homomorphism ρ^*M_X → 𝓜̄. By 11.13 ρ^*M_X = 𝓛_ρ. The map is strict if and only if 𝓛_ρ → 𝓜̄ is an isomorphism. This is σ.
- *Log prisms and charts on A.* In [K1, 3.3] 𝓜 with its δ_log-structure has to come from a prelog prism (A, I, M). Then M → 𝓜(A) is a chart. Let M′ ⊆ 𝓜(A) be the image of M. It is integral, and M′ → 𝓜(A) is a chart: for the associated log structures the map from that of M to that of M′ is surjective, and its composite with the map to 𝓜 is an isomorphism. So the object is in 𝒞_ch(X, 𝓛). Conversely let M → 𝓜(A) be a chart. Then δ_log: 𝓜(A) → A restricts to a δ_log-structure on M, so (A, I, M) is a prelog prism. By 8.5(c) the δ_log-structure of 𝓜 is the only one that extends it. So 𝓜 comes from (A, I, M).
- *Saturation.* Let 𝓜 be an integral log structure with 𝓜̄ ≅ 𝓛_ρ. As M_X has saturated charts étale locally, so has 𝓛_ρ by 9.3(c), and 𝓛_ρ is saturated. By the argument in 8.10(b) 𝓜 is saturated.
- *Charts of the map to X.* Étale locally on Spf(A/I) the map ρ factors through an étale Spf S → X on which M_X has a chart P → M_X(S) with P fine and saturated, by 11.11(d). As the map is strict, P is a chart of both sides. So the condition on the charts is always satisfied.
- *Maps and covers.* The maps are the same by definition. A cover in [DLMS] is a strict map that is a cover of prisms. All maps in 𝒞(X, 𝓛) are strict by 11.5(a).

*Crystals.* By [DLMS, 3.2, 3.3] vector bundles and F-crystals on the strict site are compatible families of vector bundles, or of modules with Frobenius, over its objects, as in 5.6 and 5.11. So the claim is 11.8, because 𝓛 is locally charted by 11.13. ∎

*Remarks.*

1. The same proof with "integral" in place of "fine and saturated" shows: if M_X is integral with integral charts étale locally, the opposite of 𝒞_ch(X, 𝓛) is the strict variant in [K1, 4.6]. The bounded p-power torsion of X is an assumption in [DLMS] and not used in the proof.
2. In general 𝒞_ch(X, 𝓛) ≠ 𝒞(X, 𝓛), by test 1 of 9.13.
3. [DLMS, 3.6] shows for semistable X that the strict site and the larger one, in which the map to (X, M_X) need not be strict, have the same F-crystals. This is not proved here.

**11.15 (semistable formal schemes; not in Lean).** Let k be a perfect field of characteristic p, W = W(k), 𝒪_K = W[u]/E for an Eisenstein polynomial E, and π the image of u. Let X be a semistable p-adic formal scheme over 𝒪_K: étale locally it is étale over Spf R₀ with

  R₀ = 𝒪_K⟨T_1, …, T_m, T_{m+1}^±, …, T_d^±⟩/(T_1⋯T_m − π).

Let M_X be the log structure 𝒪 ∩ 𝒪[1/p]^× on X_ét. We use that, for every étale map Spf R → Spf R₀, e_j ↦ T_j is a chart ℕ^d → M_X(Spf R) on Spf R, see [ČK, 1.6] and [DLMS, §2.2]. For j > m the element T_j is a unit, so e_j has no influence on the log structure. We assume that X is quasi-compact and has affine diagonal.

*Claim.* X has an affine étale cover Spf R_i → X, i = 1, …, r, such that every R_i is a framed chart in the sense of item 2 of 7.9, with coordinates T_{i,1}, …, T_{i,d_i}. Let S_i = (𝔖_{R_i}, (E)) be the prism of 7.9 with these coordinates and δ_log = 0. Then F-crystals on 𝒞(X, M_X), and so on (X, M_X)^str, are finite projective 𝔖_{R_i}-modules N_i with isomorphisms Φ_i: φ^*N_i[1/E] ≅ N_i[1/E] and compatible isomorphisms ε_{ij} over the rings of the S_{ij} that satisfy the cocycle condition over the rings of the S_{ijk}.

*Proof.* By 11.12(c) there is an affine étale cover by Spf R_i such that every R_i is in E(R₀) for one of the rings R₀. We show that such a ring R = R_i is a framed chart. Let Λ₁ = W[T_1, …, T_m, T_{m+1}^±, …, T_d^±] and u = T_1⋯T_m. Then R₀/(p, π) = Λ₁/(p, u), and R/(p, π) is étale over it. By [Stacks, Tag 04D1] there is an étale Λ₁-algebra P′ with P′/(p, u) ≅ R/(p, π). Let 𝔖_R be its (p, u)-adic completion. Then 𝔖_R/E is complete and étale over 𝔖_{R₀}/E = R₀, with the same reduction modulo (p, π) as R. As (p, π)/(p) is nilpotent in R₀/p, both are the same object of E(R₀), by 9.2(a). So R = 𝔖_R/E. Now S_i is framed for the chart ℕ^{d_i} by item 2 of 7.9, and 11.9 and 11.14 apply. ∎

If X is quasi-compact but the intersections are not affine, or if X is not quasi-compact, 11.10(c) still describes the F-crystals on 𝒞(X, M_X) by those on affine pieces.

### Tests and Lean files

**11.16 (tests; 2, 3 and 4 ✔).**

1. *The projective line.* Let X be the p-adic completion of ℙ¹ over ℤ_p, with the trivial log structure, covered by X_0 = Spf ℤ_p⟨T⟩ and X_1 = Spf ℤ_p⟨T^{−1}⟩, and let 𝒪(1) be the line bundle on X. For Z in 𝒫(X) let 𝓕(Z) = ρ_Z^*𝒪(1)/p. This is a module over A_Z/J_Z = (A_Z/I_Z)/p and a crystal. In 11.10(c) it is given by free modules of rank 1 over X_0 and X_1 and the isomorphism ε_{01} that is multiplication by T or by T^{−1}, according to the convention.
   *An object that does not lie over an affine open subset.* Let D = 𝔽_p[a, b, c, d]/(a + d − 1, ad − bc). The points of Spec D are the idempotent 2×2-matrices of rank 1, and the image of the matrix gives a surjective map Spec D → ℙ¹. It is a bundle of affine lines, so the map Pic ℙ¹ → Pic D is injective, and the pullback of 𝒪(1) is not trivial. As D is smooth over 𝔽_p, there is a complete ring A without p-torsion with A/p = D and with a lift of the Frobenius. So (A, (p)) with Spec D → X is an object Z of 𝒫(X), with 𝓕(Z) not free. The element ρ_Z ∈ X(D) is not in X_0(D) ∪ X_1(D). So the functor of X is not the union of those of X_0 and X_1, and the covering map T → T′ in 11.1(b) is needed.
2. *Étale modulo p is not enough.* Let X = Spf ℤ_p and Y = Spf 𝔽_p. The map Y_1 → X_1 is an isomorphism, but Y_2 → X_2 is Spec 𝔽_p → Spec ℤ/p², which is not flat. With a definition by n = 1 alone, 11.11(a) would fail: X_1 = Y_1 would give a map X → Y over X, that is, a map 𝔽_p → ℤ_p.
3. *Étale covers that are not open covers.* Let q = p² and X′ = Spf W(𝔽_q) → X = Spf ℤ_p. It is étale locally surjective. The element of X(𝔽_p) does not lift to X′(𝔽_p), and passing to open subsets of Spec 𝔽_p does not help. So 11.1(b) has to allow all covering maps of E(T).
4. *Affine and trivial cases.* For X = Spf R and 𝓛 given by a log structure on Spf R, 11.6 and 11.9 are 9.9 and 9.11. For X = ∅ we have X(T) = ∅ unless T = 0. So 𝒞(∅, 𝓛) has the zero prism as its only object, up to isomorphism. This uses that X(0) has one element.
5. *A log structure without a chart on X.* On X as in test 1 let M_X be the log structure of the divisor T = 0: on X_0 it is associated with ℕ → ℤ_p⟨T⟩, 1 ↦ T, and on X_1 it is trivial. On X_0 ∩ X_1 the element T is a unit, so both are trivial there. X is not affine, and M_X has no chart on X. Indeed let m be a section of M_X over X. On X_0 the sheaf M_X/𝒪^× is the constant sheaf ℕ on the closed subset T = 0, which is connected, so m = T^n·v with n ≥ 0 and v ∈ ℤ_p⟨T⟩^×. On X_1 m is a unit. So α(m) is an element of H⁰(X, 𝒪) = ℤ_p that is a unit, and T^n·v is constant, so n = 0. So M_X(X) = ℤ_p^×, and the log structure of any P → M_X(X) is trivial. But M_X is not. By 11.10(c) the crystals on 𝒞(X, M_X) are crystals on 𝒞(ℤ_p⟨T⟩, ℕ) and on 𝒫(ℤ_p⟨T^{−1}⟩) with an isomorphism over 𝒫(ℤ_p⟨T^±⟩).
6. *Intersections that are not affine.* Let X be two copies of the p-adic completion of the affine plane over ℤ_p, with coordinates T_1 and T_2, glued along the open subset D(T_1) ∪ D(T_2). Here X is quasi-compact, but the intersection of the two copies is not affine. So 11.9 does not apply to this cover, and 11.10(c) does. The intersection is described by its two affine open subsets and their intersection, which is affine.

In Lean, test 2 is stated for every R ⟶ R/p with p ≠ 0 in R, and for ℤ_p. Test 3 is the covering map 𝔽_p → S with S/p ≅ 𝔽_q over X = Spf 𝔽_p. In test 4 the affine case is stated for the formal scheme Spf R of Tau Ceti, and for X = ∅ every object has the zero ring. There are more tests: the constant functor with two points is not additive; the étale points of Spf R are the maps in E(R); the scheme Spec ℚ is not a p-adic formal scheme; if M_X consists of units, the strict site has the same F-crystals as the category of all log prisms, for every X; ℕ is saturated, and the submonoid of ℕ generated by 2 and 3 is integral but not saturated.

**11.17 (Lean files).** Paths are relative to `LogPrismatic/LogPrismatic/`. The files of the first table are in the state "proved, not offered".

| File | Content | Roadmap of Tau Ceti |
|---|---|---|
| `Etale/Functor.lean` | 11.1, and the affine étale covers of 11.9; no prisms, no log structures | none (functors on complete rings) |
| `Etale/LogFamily.lean` | 11.2 for any category with étale sites; no prisms | CrystallineCohomology, CR.5:log-algebra.1 |
| `Prismatic/Etale/{Points,CoverOver}.lean` | points with values in A/I; étale covers of Spf(A/I) and of prisms | PrismaticCohomology, §6.1 |
| `Prismatic/Log/{LogPrismOverFunctor,FunctorRestrict}.lean` | 11.3, 11.4, 11.5(a), (b) | [IV], §8.20 |
| `Prismatic/Log/{FunctorSite,FunctorTrivial}.lean` | 11.5(c), (d); 11.5(e) | [IV], §8.20 |
| `Pullback/Product.lean`, `Crystal/{Determined,Product}.lean` | a crystal on a finite product is the product of its values; no prisms | [III], §7.2 |
| `Crystal/{FamilyDescent,Disjoint,Family}.lean` | 9.1 for covers with several members, and families of crystals; no prisms | [III], §7.2 |
| `Prismatic/Log/{FunctorDescent,FunctorChart}.lean` | 11.6, 11.7, 11.8 | [III], §7.2; [IV], §8.20 |
| `Prismatic/Etale/{SiteProduct,CechObjectProduct}.lean` | products of Čech objects, for 9.11 and 11.9 | [IV], §8.20 |
| `Prismatic/Log/FunctorCech.lean` | 11.9 | [IV], §8.20 |
| `FormalScheme/Points.lean` | 11.10(a), (b); no prisms, no log structures | [I], §1.0 |
| `Prismatic/Log/FormalScheme.lean` | 11.10(c) | [IV], §8.20 |
| `Etale/{AffineCover,AffineFactorization}.lean` | étale maps of affine schemes and finite étale covers, in the language of `EtaleGeometry` | [I], §1.0 |
| `Etale/{EtalePoints,SpecialFibre,SpecialFibreSite,SpecialFibreSheaf,SurjectiveCover}.lean` | 11.11 for any category with étale sites and any functor with a special fibre; no prisms, no log structures | [I], §1.0 |
| `FormalScheme/{PAdic,Etale,AffineEtaleCover}.lean` | p-adic formal schemes and their special fibres, 11.11, 11.12 | [I], §1.0 |
| `Category/CommMonColimit.lean` | filtered colimits of commutative monoids | none (general category theory) |
| `Etale/{SiteLogCharts,SiteCovers,PointFamily,PointInverseImage,PointExtension,PointEquivalence,PointCover,LogFamilyHom}.lean` | 11.13 for any category with étale sites; no prisms | CrystallineCohomology, CR.5:log-algebra.1 |
| `FormalScheme/LogStructure.lean` | 11.13; no prisms | CrystallineCohomology, CR.5:log-algebra.1 |
| `Log/Saturated.lean`, `Etale/Saturated.lean` | saturated monoids and log structures; no prisms | CrystallineCohomology, CR.5:log-algebra.1 |
| `Prismatic/Etale/PrelogPrismChart.lean` | log structures with δ_log that come from a prelog prism, for 11.14 | [IV], §8.20 |
| `Prismatic/Log/{LogPrismOverSite,StrictSite,FormalSchemeStrictSite}.lean` | 11.14 | [IV], §8.20 |
| `Examples/{FormalScheme,StrictSite}.lean` | 11.16 | |

| Statement | Lean |
|---|---|
| 11.1 | `FormalFunctor`, `FormalFunctor.spf`, `FormalFunctor.ofPoint`, `FormalFunctor.fiberProd`; (a) `FormalFunctor.IsAdditive` and its instances; (b) `FormalFunctor.IsEtaleLocallySurjective`, `FormalFunctor.IsEtaleLocallySurjective.fiberSnd`; (c) `FormalFunctor.IsDisjointUnion` |
| 11.2 | `EtaleGeometry.LogFamily`, `EtaleGeometry.LogFamily.pullback`, `EtaleGeometry.LogFamily.unit`; (a) `EtaleGeometry.LogFamily.exists_of_logStructure`, `LogPrismOverFunctor.exists_isInverseImage_of_bijective` |
| 11.3 | `LogPrismOverFunctor`, `LogPrismOverFunctor.toPoints`; the affine case `LogPrismOverFunctor.isEquivalence_ofPoint_id`, `LogPrismOverFunctor.isEquivalence_ofPoint_of_bijective` |
| 11.4 | (a) `LogPrismOverFunctor.toElements`, `LogPrismOverFunctor.isEquivalence_toElements`; (b) `LogPrismOverFunctor.ofPoint`, `LogPrismOverFunctor.isEquivalence_pointToElements` |
| 11.5 | (a) `LogPrismOverFunctor.isInverseImage_log`, `LogPrismOverFunctor.isIso_iff`; (b) `LogPrismOverFunctor.exists_baseChange`, `LogPrismOverFunctor.existsUnique_desc`; (c), (d) instances of `HasFlatPushouts`, `HasFiniteProducts`, `PreservesFiniteProducts` and `HasEpiProjections`; (e) `LogPrismOverFunctor.isEquivalence_toPoints` |
| 11.6 | `LogPrismOverFunctor.isEquivalence_crystalToDatum`, `LogPrismOverFunctor.isEquivalence_vectorBundleToDatum`, `LogPrismOverFunctor.isEquivalence_fCrystalToDatum`; the objects of a descent datum as families of crystals `LogPrismOverFunctor.isEquivalence_crystal_toFamily`, `LogPrismOverFunctor.isEquivalence_vectorBundle_toFamily`, `LogPrismOverFunctor.isEquivalence_fCrystal_toFamily`; homomorphisms over X″ and X‴ as families `LogPrismOverFunctor.bijective_restrict_toFamilyPairs`, `LogPrismOverFunctor.bijective_restrict_toFamilyTriples` |
| 11.7 | `LogPrismOverFunctor.isEquivalence_crystal_of_isDisjointUnion`, `LogPrismOverFunctor.isEquivalence_vectorBundle_of_isDisjointUnion`, `LogPrismOverFunctor.isEquivalence_fCrystal_of_isDisjointUnion` |
| 11.8 | `LogPrismOverFunctor.hasGlobalChart`, `LogPrismOverFunctor.exists_prismCover_hasGlobalChart`, `LogPrismOverFunctor.isEquivalence_restrict_hasGlobalChart`, `LogPrismOverFunctor.isEquivalence_restrict_vectorBundle_hasGlobalChart`, `LogPrismOverFunctor.isEquivalence_restrict_fCrystal_hasGlobalChart` |
| 11.9 | `FormalFunctor.IsAffineEtaleCover`, `CompleteRing.IsEtaleCovering.isAffineEtaleCover`; step 1 `LogPrismOverFunctor.exists_isUniversalLift`; (a) `LogPrismOverFunctor.isCechObject_of_isLimit`, `LogPrismOverFunctor.exists_isCechObject`; (b) `existsUnique_of_isLimit_prod`; (c) `IsCechObject.crystalEquivalence`, `IsCechObject.vectorBundleEquivalence`, `IsCechObject.fCrystalEquivalence`, with `LogPrismOverFunctor.exists_isCover_isOrientable` |
| 11.10 | `FormalScheme.points`, `FormalScheme.bijective_ofPoint_spf`; (a) an instance of `FormalFunctor.IsAdditive`, `FormalScheme.isDisjointUnion_of_disjoint`; (b) `FormalScheme.isEtaleLocallySurjective_of_iSup_eq_top`; (c) `LogPrismOverFunctor.isEquivalence_crystalToDatum_openCover`, `LogPrismOverFunctor.isEquivalence_vectorBundleToDatum_openCover`, `LogPrismOverFunctor.isEquivalence_fCrystalToDatum_openCover`, and for the intersections `LogPrismOverFunctor.bijective_restrict_inf`, `LogPrismOverFunctor.bijective_restrict_inf₃` |
| 11.11 | `FormalScheme.IsPAdic`, `FormalScheme.specialFibre`, `FormalScheme.specialFibreι`, `FormalScheme.IsEtalePoint`, `FormalScheme.etalePoints`; (b), (c) `FormalScheme.etaleSheafEquiv`, and for coverings `EtaleGeometry.SpecialFibre.functorPushforward_mem_iff`; that the étale points cover X_1 `FormalScheme.isCovered`; (d) `FormalScheme.isLocallyEtale`, `FormalScheme.isPointCover` |
| 11.12 | (b) `FormalScheme.isAffineEtaleCover`; (c) `FormalScheme.exists_isAffineEtaleCover` |
| 11.13 | `FormalScheme.EtaleLog`, `FormalScheme.toEtaleLog`, `FormalScheme.isEquivalence_toEtaleLog`; the log structures t^*M `EtaleGeometry.SiteLog.InverseImages`, `EtaleGeometry.SiteLog.nonempty_inverseImages`; log structures on E(X) as sheaves `EtaleGeometry.EtalePoints.forall_isLogStructure_iff`; the last claims `EtaleGeometry.EtalePoints.isIntegral_toSiteLog_iff`, `FormalScheme.isLocallyCharted_of_cover` |
| 11.14 | the log prisms over (X, M_X) `LogPrismOverSite`, `LogPrismOverSite.isEquivalence_ofFamily`; the strict site `LogPrismOverSite.strictSite`, `LogPrismOverSite.strictSite_iff`, `FormalScheme.isEquivalence_strictSiteFunctor`; *log prisms and charts on A* `IsFromPrelogPrism`, `isFromPrelogPrism_iff`; *saturation* `EtaleGeometry.PrelogStructure.IsLogStructure.isSaturated_of_reduction`; *charts of the map to X* `FormalScheme.hasLocalCharts`; crystals `LogPrismOverSite.isEquivalence_restrict_strictSite`, `LogPrismOverSite.isEquivalence_restrict_vectorBundle_strictSite`, `FormalScheme.isEquivalence_restrict_fCrystal_strictSite` |

Not formalized: 11.2(b); (F1), (F2) and the category X_ét in 11.11, and that every étale X_1-scheme lifts to X; the remarks, except the first one after 11.13, which is the definition of `LogPrismOverSite`; 11.15; tests 1, 5 and 6 of 11.16.

Differences between Lean and the text. None of them weakens a statement that is marked ✔.

- *Families of maps.* In Lean "étale locally surjective" is a property of a family of maps X_i → X with any index set: every point of X lifts, on a finite étale covering family of Spf T, to points of some of the X_i. For one map it is 11.1(b), and for an open cover it replaces the map ⊔ X_i → X. So 11.6 and 11.10(c) are one theorem, and the disjoint union of functors is not constructed. It appears in 11.7 as a property of a family of maps.
- *11.1(a).* An additive functor is one that gives a bijection for every ring T that is a finite product of rings T_i, with any finite index set. The empty product is the condition on X(0).
- *11.2(a)* is proved in the form that is used: every log structure on Spf R is the member at id_R of a log structure on the functor. The statement on homomorphisms is not stated.
- *11.3.* The affine case is an equivalence of categories, and not an isomorphism.
- *11.6.* A crystal with descent datum is stated on the category of the pairs of an object Z and a lift of its point to one of the X_i. That this is a family of crystals on the 𝒞(X_i, 𝓛_i), and that the isomorphism and the cocycle condition are families over the X_i ×_X X_j and X_i ×_X X_j ×_X X_k, is proved separately.
- *11.9(c).* As in 9.11, a crystal is in Lean a module over ∏ A_{S_i} with a descent datum over the rings of S^(1) and S^(2). The description by modules over the single rings is not spelled out.
- *11.10.* Lean takes all formal schemes of Tau Ceti, and not only the p-adic ones. The functor of points only sees the maps from the Spf T with the p-adic topology. So the statements are true in general, but they describe X itself only if X is p-adic.
- *Log structures on X.* In 11.1 to 11.10 𝓛 is in Lean always a log structure on the functor of points. By 11.13 these are the log structures on the étale site of X.
- *11.11.* See the end of 11.11. A p-adic formal scheme is in Lean a formal scheme of Tau Ceti that is covered by open subsets Spf R, and X_1 is its closed subscheme given by the ideal generated by p. The schemes X_n for n > 1 do not occur.
- *11.12.* "Affine diagonal" is assumed for the scheme X_1, as in (a). In (c) the covering consists of affine objects, and the refinement is a finite subfamily.
- *11.13.* A log structure on E(X) is in Lean a functor M with a homomorphism α to 𝒪 whose restriction to E(S) is a log structure for every (S, s) in E(X). That this means that M is a sheaf for the coverings of E(X) with values in log rings is the theorem `forall_isLogStructure_iff`.
- *11.14.* "Fine and saturated" is the hypothesis that X has a covering by étale maps Spf R_k → X such that M_X has a chart by a finitely generated saturated monoid on every Spf R_k. The torsion of X may be unbounded. As everywhere, the category in Lean is the opposite of the site. The conditions on an object are the three of [DLMS, 2.3]: 𝓜 is saturated, it comes with δ_log from a prelog prism, and the map to (X, M_X) has charts by finitely generated saturated monoids étale locally.

*Left for later.* 11.15 needs the framed charts in item 2 of 7.9, which are not in Lean yet.

*The category of the T.* In Lean the étale sites of Spf T and of Spf(A/I) are those of the two kinds of objects of `SpfCat` (9.15). So a log structure on X is a family that is indexed by all objects of `SpfCat` with a point of X: complete rings T with t ∈ X(T), and bounded prisms (A, I) with ρ ∈ X(A/I). In 11.4(b) the object Spf T for T = A_Z/I_Z is the complete ring, with the identity as map to the prism. So 11.4(b) connects the new category with `LogPrismOver`, and the theorems for `LogPrismOver` are used without change. The definition of an object uses σ̃ and not σ: a strict homomorphism from the log structure of one point to that of another.

*The strict site.* (X, M_X)^str has no definition in Tau Ceti. In Lean it is defined with M_X on E(X), and not with a log structure on the functor of points: an object of `LogPrismOverSite` is a bounded prism (A, I) with ρ ∈ X(A/I), an integral log structure 𝓜 with δ_log on E(A, I), and homomorphisms from the M_X(S, s) to 𝓜̄ that make 𝓜̄ the inverse image of M_X. So no choice of inverse images enters the definition. The étale site of Spf A in the remark in 11.11 is E(A, I) by definition.

*Replacing parts of this section.* 11.11 is planned in Tau Ceti in [I], §1.0, where p-adic formal schemes are the systems in (F1). In Lean 11.13 and 11.14 use only the structure `EtaleGeometry.EtalePoints`: a class of étale points of a functor such that every point factors through them étale locally, and the factorizations are unique in the same sense. So it does not matter which of the two definitions of a p-adic formal scheme is used. 11.1 to 11.9 hold for every functor, for example for those of formal algebraic spaces.

*Not contained in this section:* the larger site of [DLMS, 2.3] in which the maps to (X, M_X) need not be strict; crystals on the complement of V(p, I), see 9.14; stacks, for which X(T) is a groupoid.

## 12. The crystalline comparison

This is stage 10. It is on paper only; the plan for Lean is in 12.16. Over a base prism with the ideal (p), log prismatic cohomology is compared with log crystalline cohomology. The results are:

- for a framed chart (R, P) of Cartier type over a base log prism B with ideal (p), the cohomology of every crystal 𝓜 of 𝒪/p^m-modules on the log prismatic site of the Frobenius twist (R^(1), P) is the log crystalline cohomology of (R, P) with coefficients in a crystal 𝓜^cr (12.9). For 𝓜 = 𝒪/p^m the crystal 𝓜^cr is the structure sheaf;
- if φ_A is flat, for example for A = W(k) or W(k)⟦u⟧, this says φ_A^*Hⁱ(log prismatic) = Hⁱ(log crystalline), with Frobenius (12.10);
- the isomorphism does not depend on the framing (12.11);
- both sides are computed by the log de Rham complex of a lift of R (12.12). So prismatic cohomology vanishes above the relative dimension, and it commutes with base change that need not be flat (12.13).

If all log structures are trivial, these are the results for prismatic and crystalline cohomology. Every smooth algebra over A/p then satisfies the assumptions locally, see test 1 in 12.14.

*The idea.* In a p-torsion-free δ-ring T the elements z with z^p ∈ pT are exactly those with divided powers (12.3). So a divided power thickening T → T/K with a δ-structure becomes a prism over the Frobenius twist: the Frobenius of T/p factors through T/K. This gives a map from the Čech complex on the prismatic side to the one on the crystalline side. In coordinates the two differ by adjoining p-th roots of the coordinates of the framings (12.8). Roots are split off by the grading by exponents modulo p, and this gives an explicit homotopy. No flatness of the relative Frobenius is used, which fails for semistable charts (remark 1 after 12.2). This is where Cartier type enters.

References: [BS, §5], [K1, §6 and Appendix B], [Ka] K. Kato, *Logarithmic structures of Fontaine–Illusie*, [BdJ] B. Bhatt, A. J. de Jong, *Crystalline cohomology and de Rham cohomology*, arXiv:1110.5001, and the Stacks project. 12.15 compares the proof with the literature.

### Setting

**12.1 (the base and the chart).** Let B be a charted log prism over (A/p, P₀) with prism (A, (p)) and ρ = id. So A is a p-complete δ-ring without p-torsion. Let s₀ be a section of rank one of its monoid, and a₀: P₀ → A the homomorphism q ↦ α(s₀(q)). Then δ(a₀(q)) = 0, so φ(a₀(q)) = a₀(q)^p. Examples are P₀ = {1}, and P₀ = ℕ with 1 ↦ 0 ∈ W(k) or 1 ↦ u ∈ W(k)⟦u⟧.

Let f: P₀ → P be a homomorphism that satisfies (P2) of 10.9. Write G = P^gp/f(P₀^gp), with the basis (b_j)_{j ∈ N}, and χ(q) ∈ G for the class of q ∈ P. Let N′ be a further set, the coordinates without log structure. We assume:

- (P3) (i) if q, q′ ∈ P have the same class in G, there are q″ ∈ P and a, a′ ∈ P₀ with q = q″f(a) and q′ = q″f(a′);
  (ii) if q ∈ P and χ(q) ∈ pG, then q = q₁^p f(q₀) for some q₁ ∈ P and q₀ ∈ P₀.

Let Λ = A ⊗_{ℤ[P₀]} ℤ[P][X_j : j ∈ N′], where P₀ acts on A by a₀, let Λ → Λ′ be étale, and let R̃ be the p-completion of Λ′. Put R = R̃/p = Λ′/p, with the chart θ: P → R and x_j the image of X_j.

*Remarks on (P3).* (i) says that f is integral in the sense of [Ka, 4.1]. (ii) says that the relative Frobenius of f is exact, by the proof of 12.2(b). Together this is Cartier type [Ka, 4.8]. Examples:

1. P₀ = {1}. Then (i) is clear, because P → P^gp = G is injective, and (ii) says: if g ∈ P^gp and g^p ∈ P, then g ∈ P. This holds for every saturated P, in particular for ℕ^N and ℤ^N.
2. P₀ = ℕ → P = ℕ^d, 1 ↦ e₁ + … + e_m, with 1 ≤ m ≤ d. This is the semistable case. Every class χ contains exactly one element q_χ whose smallest coordinate among the first m is 0, and the class is q_χ + ℕ·f(1). This gives (i). As pq_χ has the same property, q_{pχ} = pq_χ, which gives (ii).
3. ℕ → ℕ², 1 ↦ e₁ + ke₂ with k ≥ 2 satisfies (P2) and (i), but not (ii): see test 4 in 12.14.

**12.2 (lemma).**

(a) ℤ[P] is flat over ℤ[P₀]. So Λ and Λ′ are flat over A, R̃ has no p-torsion, and R̃/p^m = Λ′/p^m is flat over A/p^m.

(b) Let P^(1) be the pushout of P along the p-th power map P₀ → P₀. Then P^(1) → P, (q₁, q₀) ↦ q₁^p f(q₀), is injective, and its image is {q ∈ P : χ(q) ∈ pG}.

(c) There is exactly one lift of the Frobenius φ on R̃ that extends φ_A, with φ(q) = q^p for q ∈ P and φ(X_j) = X_j^p. So R̃ is a δ-ring over A with δ(q) = 0 and δ(X_j) = 0. Let S be the split object with the ring R̃, given by P → R̃ and δ_log = 0. With the map B → S|₀ given by s₀, it is a relative framed object of 𝒞((R, P)/B).

(d) Let R̃^(1) be the p-completion of R̃ ⊗_{A,φ} A, and F: R̃^(1) → R̃, r ⊗ a ↦ φ(r)a. For m ≥ 1 let Σ_m ⊆ R̃/p^m be the R̃^(1)-submodule generated by the q·X^e with q ∈ P and e ∈ ℕ^(N′), 0 ≤ e_j < p, such that χ(q) ∉ pG or e ≠ 0. Then F is injective modulo p^m, and

  R̃/p^m = F(R̃^(1)/p^m) ⊕ Σ_m.

*Proof.* (a) For a class χ let P_χ ⊆ P be the set of its elements. By (i) the subsets q·f(P₀) of P_χ, for q ∈ P_χ, form a directed system with union P_χ. As P is integral and f is injective on P₀, each ℤ[q·f(P₀)] is a free ℤ[P₀]-module of rank one. So ℤ[P] = ⨁ ℤ[P_χ] is a sum of filtered unions of free modules. The rest follows, since Λ → Λ′ is flat.

(b) The image is contained in this set, and (ii) says that it is all of it. Let q₁^p f(a) = q₂^p f(b) with q₁, q₂ ∈ P and a, b ∈ P₀. Then p(χ(q₁) − χ(q₂)) = 0, so χ(q₁) = χ(q₂), as G has no torsion. By (i) q₁ = q₃f(a₁) and q₂ = q₃f(a₂). In P^(1) we have (q₁, a) = (q₃, a₁^p a) and (q₂, b) = (q₃, a₂^p b). The equation becomes q₃^p f(a₁^p a) = q₃^p f(a₂^p b). As P is integral and f is injective, a₁^p a = a₂^p b, so the two elements are equal.

(c) φ is defined on Λ by the formula, because φ(a₀(q)) = a₀(q)^p. It lifts the Frobenius. As Λ′/p^m is étale over Λ/p^m, it extends uniquely to a lift of the Frobenius on Λ′/p^m for every m, and so to R̃.

Let Y be in 𝒞((R, P)/B), with ring T, and let (s, (t_j)) be a relative framing of Y. As the ideal of Y is (p), T is p-complete without p-torsion. The map A → T, q ↦ α(s(q)), X_j ↦ t_j is a ring map Λ → T, because s∘f is the image of s₀. Modulo p it is the restriction of Λ′ → R → T/p. As Λ′ is étale over Λ, there is exactly one g: R̃ → T that extends it and lifts R → T/p. The maps g∘φ and φ∘g agree on Λ, as s is of rank one and δ(t_j) = 0, and modulo p. So they are equal, and g is a δ-map. By 7.5(c), in the form for relative framings (10.9), S is framed.

(d) We first show this for Λ. Write Λ_m = Λ/p^m, and Λ^(1) = Λ ⊗_{A,φ} A. As φ∘a₀ = a₀∘(p-th power), Λ^(1) = A ⊗_{ℤ[P₀]} ℤ[P^(1)][X_j], with the action of P₀ on A by a₀. So F on Λ^(1) is the A-linear map given by P^(1) → P and X_j ↦ X_j^p. As a ℤ[P₀]-module ℤ[P] is the direct sum of the ℤ[q ∈ P : χ(q) ∈ c] for c ∈ G/pG, and the summand for c = 0 is ℤ[P^(1)] by (b). Also ℤ[X] = ⨁_e ℤ[X^p]·X^e. Tensoring with A/p^m gives the claim for Λ, with a complement Σ that is stable under Λ^(1).

For Λ′ it is enough to show that Λ′^(1)_m ⊗_{Λ^(1)_m} Λ_m → Λ′_m is an isomorphism, because then the decomposition is the base change of that for Λ_m along Λ^(1)_m → Λ′^(1)_m. Both sides are étale over Λ_m, so it is enough to show this for m = 1. The composite Λ₁ → Λ^(1)₁ → Λ₁, r ↦ r ⊗ 1 ↦ r^p, is the Frobenius. So the left side is Λ′₁ ⊗_{Λ₁, Frob} Λ₁, and the map is r ⊗ l ↦ r^p l. It is an isomorphism for étale maps (Stacks, Tag 0EBS). ∎

*Remarks.*

1. *F is not flat in general.* For m = d = 2 in example 2 F is modulo p the map A/p ⊗ ℤ[P^(1)] → A/p ⊗ ℤ[ℕ²]. Here ℤ[P^(1)] = ℤ[y₁, y₂, u]/(y₁y₂ − u^p), with y_i ↦ T_i^p and u ↦ T₁T₂. Over a field this ring is not regular at the origin. The polynomial ring is regular, so it is not flat over it, because regularity descends along faithfully flat maps.
2. If P₀ = {1} and P = ℕ^N or ℤ^N, or if P = P₀, then F is flat: R̃ is free over R̃^(1) modulo p^m, with a basis of monomials.

### Divided powers

**12.3 (lemma; [BS, 2.35]).** Let T be a p-complete δ-ring without p-torsion, and K_T = {z ∈ T : z^p ∈ pT}. For z ∈ T and n ≥ 0 let γ_n(z) = zⁿ/n! ∈ T[1/p].

(a) K_T is an ideal, it contains p, and it is the set of the z with φ(z) ∈ pT.

(b) γ_n(z) ∈ K_T for all z ∈ K_T and n ≥ 1. So K_T is an ideal with divided powers.

(c) Every ideal K of T with γ_n(K) ⊆ K for all n ≥ 1 is contained in K_T.

(d) Let K ⊆ T be the ideal generated by p and the γ_n(z_i), n ≥ 1, for elements z_i ∈ K_T. Then γ_n(K) ⊆ K for all n ≥ 1.

*Proof.* (a) φ(z) ≡ z^p modulo p, so K_T is the kernel of T → T/p → T/p, the second map being the Frobenius.

(b) *Step 1:* if z ∈ K_T, then y = z^p/p ∈ K_T. We have φ(z) = z^p + pδ(z) = p(y + δ(z)), so φ(y) = φ(z)^p/p = p^{p−1}(y + δ(z))^p ∈ pT. Now use (a).
*Step 2:* put y₀ = z and y_{k+1} = y_k^p/p. All y_k are in K_T, and y_k = z^{p^k}/p^{(p^k−1)/(p−1)}. Let n = ∑ n_k p^k with 0 ≤ n_k < p. As the valuation of n! is ∑ n_k(p^k − 1)/(p − 1), γ_n(z) is ∏ y_k^{n_k} times a unit of ℤ_(p). For n ≥ 1 this is in K_T.

(c) z^p = p!·γ_p(z).

(d) By γ_n(x + y) = ∑ γ_i(x)γ_{n−i}(y) and γ_n(ax) = aⁿγ_n(x) it is enough to consider generators. We have γ_n(p) = pⁿ/n! ∈ pℤ_(p), and γ_n(γ_e(z)) = (ne)!/(n!(e!)ⁿ)·γ_{ne}(z), where the factor is an integer for e ≥ 1. ∎

The divided powers on an ideal of T are unique, since T has no p-torsion. If K is as in (c) and contains p, they induce divided powers on K/p^m ⊆ T/p^m, because γ_n(p^m t) = p^{mn}tⁿ/n! ∈ p^m T for n ≥ 1.

### Log crystalline cohomology over a chart

**12.4 (the category).** The definitions are those of section 6 without δ. *We use 6.2, 6.3 and 6.4 in the following form.* Let T be a ring, K ⊆ T an ideal in its Jacobson radical, and α: M → T, π: M → P homomorphisms with (T1), (T2) and (T3) for the group 1 + K. The proofs of 6.2, 6.3, 6.4(a) and (b) use only that 1 + K is a group of units. So they hold for such data. There is the pushforward g_*M = (M × (1 + K′))/~ along a ring map g: T → T′ with g(K) ⊆ K′, and it has the universal property of 6.4(a). If T and T′ are δ-rings, g is a δ-map and M has a δ_log, then so has g_*M.

Fix m ≥ 1. A *charted log thickening* of (R, P) over (A/p^m, P₀) is X = (T, K, M, ρ, π, s_X), where

- T is an algebra over A/p^m, and K ⊆ T is an ideal that contains p and has divided powers γ with γ_n(p) = pⁿ/n!;
- ρ: R → T/K is a map of A-algebras;
- α: M → T and π: M → P are as above, with (T1) to (T3) for 1 + K and α(x) mod K = ρ(θ(π(x)));
- s_X: P₀ → M is a homomorphism with π∘s_X = f and α(s_X(q)) = a₀(q).

Maps are pairs (g, h) of a map g of A/p^m-algebras with g(K) ⊆ K′ that commutes with the divided powers, and a homomorphism h, compatible with all data. Let 𝒞rys_m be this category and 𝒪(X) = T. For z ∈ K we have zⁿ = n!γ_n(z), so every element of K is nilpotent, and 1 + K consists of units.

*Topology.* Let 𝒦 be the class of maps X → Y such that T_X → T_Y is faithfully flat and K_Y = K_X T_Y. For a flat map the divided powers extend uniquely to K_X T_Y (Stacks, Tag 07H1). So 𝒦 satisfies (K) of 10.1: the pushout of X → Y and X → X′ has the ring T_Y ⊗_{T_X} T_{X′}, the ideal generated by K_{X′}, and the pushforward of M_{X′}. We write Hⁱ_crys(𝓕) = Hⁱ(𝒞rys_m, 𝓕) for a crystal 𝓕 of 𝒪-modules (5.6). It is a 𝒦-sheaf, and it satisfies (A2) in 10.3, by descent along faithfully flat maps (Stacks, Tag 023M).

**12.5 (Čech complexes).** A *framing* of X is a pair (s, (t_j)_{j ∈ N′}) of a homomorphism s: P → M with π∘s = id and s∘f = s_X, and elements t_j ∈ T that lift ρ(x_j). There is no condition of rank one. Let S_m be the thickening (R̃/p^m, (p)) with the monoid P × (1 + (p)) and its obvious framing σ.

(a) For every X the map Hom(S_m, X) → {framings of X}, g ↦ g(σ), is bijective, and X has a framing.

(b) The coproduct S_m^(n) of n + 1 copies of S_m exists. Through the 0-th map its ring is the divided power polynomial ring

  (R̃/p^m)⟨W_{i,j} (j ∈ N), τ_{i,j} (j ∈ N′) : 1 ≤ i ≤ n⟩,

with the ideal generated by p and all γ_e(W_{i,j}), γ_e(τ_{i,j}), e ≥ 1. The framings σ₀, …, σ_n satisfy s_i = s₀·w_i with w_i(b_j) = 1 + W_{i,j}, and t_{i,j} = t_{0,j} + τ_{i,j}.

(c) Hⁱ_crys(𝓕) is the i-th cohomology of 𝓕(S_m) → 𝓕(S_m^(1)) → 𝓕(S_m^(2)) → …, for every crystal 𝓕. Crystals on 𝒞rys_m are the same as modules over R̃/p^m with a descent datum over the rings of S_m^(•).

*Proof.* (a) A framing gives a ring map Λ → T, which modulo K is the restriction of Λ′ → R → T/K. As Λ′ is étale over Λ and every finitely generated ideal contained in K is nilpotent, there is exactly one extension g: Λ′ → T that lifts Λ′ → T/K. It respects divided powers on (p). With s it gives the map on monoids. For the existence of a framing: P^gp = f(P₀^gp) ⊕ ⨁ ℤb_j. As in 10.9(a), send b_j to any element over it in M^gp, and P₀^gp to M^gp by s_X. This maps P into M.

(b) By (a) a map from S_m^(n) to X has to be a family of n + 1 framings of X. As in 10.9(a) this is one framing with arbitrary elements w_i(b_j) − 1 and t_{i,j} − t_{0,j} of K. The divided power polynomial ring has the corresponding universal property, if the ideal in (b) has divided powers that extend those on (p) and on the variables. This is so because the ring is the reduction of D_n in 12.6 modulo p^m.

(c) This is 10.5 with C = X in (C3), by (a), and with 10.3. The last statement is step 1 in the proof of 5.7(b), which applies to every functor 𝒪, and here 𝒞° is the whole category. ∎

*Remarks.*

1. As S_m maps to every object, (c) holds for every topology for which crystals satisfy (A2), even if only identities are coverings. So Hⁱ_crys(𝓕) does not depend on the choice of 𝒦.
2. *Comparison with the usual definition.* The log crystalline site of [Ka, §5] uses sheaves of monoids on étale X-schemes. With 𝒪 its cohomology is computed by the same complex, by [K1, 6.7 to 6.9]. For trivial log structures this is the Čech–Alexander complex of crystalline cohomology, as in the proof of [BS, 5.2]. In this section Hⁱ_crys is *defined* by 12.4. The comparison with sheaves of monoids is not proved here; it is the analogue of section 8 and 9.10.

### Thickenings with a δ-structure

**12.6 (the category 𝒯).** An object X = (T, K, M, ρ, π, s_X) of 𝒯 consists of

- a δ-ring T over A that is p-complete without p-torsion, and an ideal K ∋ p with γ_n(K) ⊆ K for all n ≥ 1;
- a monoid with α: M → T, π: M → P and a δ_log-structure, with (T1) to (T3) for 1 + K, a map of A-algebras ρ: R → T/K with α(x) mod K = ρ(θ(π(x))), and s_X: P₀ → M with π∘s_X = f, α∘s_X = a₀ and δ_log∘s_X = 0.

Maps are as in 12.4, and compatible with δ and δ_log. A *framing* is one as in 12.5 with δ_log∘s = 0 and δ(t_j) = 0. Let D₀ be the object (R̃, (p)) with the monoid P × (1 + (p)), and σ its obvious framing.

(a) D₀ is framed by σ: maps D₀ → X are the same as framings of X.

(b) The coproduct D_n of n + 1 copies of D₀ exists. Through the 0-th map its ring is the p-completion of R̃⟨W_{i,j}, τ_{i,j}⟩, with the ideal K generated by p and all γ_e(W_{i,j}), γ_e(τ_{i,j}), e ≥ 1, and with δ(1 + W_{i,j}) = 0 and δ(t_{0,j} + τ_{i,j}) = 0.

(c) (T, K, M) ↦ (T/p^m, K/p^m, M/(1 + p^m T)) is a functor u_m: 𝒯 → 𝒞rys_m, and u_m(D_n) = S_m^(n).

*Proof.* (a) The proof of 12.2(c) applies, with T/K in place of T/p for the reductions: K/p^m is an ideal whose elements are nilpotent.

(b) *The ring.* Let D = R̃⟨W_{i,j}, τ_{i,j}⟩, which has no p-torsion, and K_D the ideal in (b). As in the proof of 12.3(d) we have γ_n(K_D) ⊆ K_D for n ≥ 1. There is a unique φ on D[1/p] that extends φ on R̃ with φ(1 + W) = (1 + W)^p and φ(t₀ + τ) = (t₀ + τ)^p. Then φ(W) = (1 + W)^p − 1 = pc with c ∈ K_D, because W^p = p!γ_p(W). In the same way φ(τ) = (t₀ + τ)^p − t₀^p = pc′ with c′ ∈ K_D. So φ(γ_e(W)) = (p^e/e!)c^e ∈ pD for e ≥ 1, and γ_e(W)^p = p!γ_p(γ_e(W)) ∈ pD, and the same for τ. Hence φ maps D to D and lifts the Frobenius. So D and its p-completion are δ-rings, with the values of δ in (b). K contains p, so it is determined by K/p ⊆ D/p, and the properties pass to the completion.

*The universal property.* As in 12.5(b) a family of n + 1 framings of X is a framing σ₀ with w_i(b_j) ∈ 1 + K and t_{i,j} ∈ t_{0,j} + K such that δ(w_i(b_j)) = 0, by 7.5(b), and δ(t_{i,j}) = 0. The framing σ₀ gives a map R̃ → T. It extends to exactly one ring map D → T with W_{i,j} ↦ w_i(b_j) − 1 and τ_{i,j} ↦ t_{i,j} − t_{0,j}, because these elements have divided powers in K ⊆ T and T has no p-torsion. It commutes with φ, since it does so on generators of D[1/p].

(c) That this is a functor is clear, by the remark after 12.3; M/(1 + p^m T) is the pushforward of M to T/p^m. The second claim is the description of the rings. The proof of (b) shows that the divided powers needed in 12.5(b) exist. ∎

**12.7 (the Frobenius twist).** Let φ: A → A also denote the map of prisms (A, (p)) → (A, (p)), and B^φ = φ_*B. We regard B^φ as an object over (A/p, P₀) with the chart q ↦ a₀(q)^p and ρ = id. Let R^(1) = R ⊗_{A/p,φ} A/p, with the chart P → R → R^(1), and

  𝒞^(1) = 𝒞((R^(1), P)/B^φ).

This is the situation of 10.10 for B → B^φ. So S^(1), the base change of S, is a relative framed object of 𝒞^(1), and its ring is R̃^(1).

For X = (T, K, M, ρ, π, s_X) in 𝒯 we have φ(K) ⊆ pT by 12.3. So φ: (T, K) → (T, (p)) is a map as in 12.4. Let

  v(X) = (T, (p), φ_*M), with R^(1) → T/p, r ⊗ a ↦ φ(ρ(r))·a, and the map B^φ → v(X)|₀ induced by s_X.

(a) v is a functor 𝒯 → 𝒞^(1). It is the identity on the rings T and on the maps between them.

(b) A framing (s, (t_j)) of X induces the relative framing v(s, (t_j)) = (φ_*s, (φ(t_j))) of v(X), where φ_*s is the composite P → M → φ_*M. We have α(φ_*s(q)) = α(s(q))^p and φ(t_j) = t_j^p. If s′ = s·w with w: G → 1 + K, then φ_*s′ = φ_*s·φ(w), and φ(w(b_j)) = w(b_j)^p if both framings are of rank one.

(c) So the framings v(σ₀), …, v(σ_n) of v(D_n) give maps F_n: S^(1),(n) → v(D_n) from the coproduct of n + 1 copies of S^(1) in 𝒞^(1). They are compatible with all maps of cosimplicial objects. F₀ is the map F of 12.2(d).

*Proof.* (a) The map R^(1) → T/p is well defined and A-linear for the given structure A → T, because φ∘ρ is semilinear. It is compatible with the charts by construction: α of the class of x ∈ M is φ(α(x)), which lifts φ(ρ(θ(π(x)))). The composite P₀ → M → φ_*M is of rank one, and α maps it to φ(a₀(q)) = a₀(q)^p. Functoriality is that of the pushforward, as maps in 𝒯 commute with φ.

(b) The image of δ_log = 0 is 0, and δ(t^p) = 0 if δ(t) = 0. φ(t_j) lifts the image of x_j ⊗ 1. The formula for s·w holds by the definition of φ_*M, and φ(w(b_j)) = w(b_j)^p as δ(w(b_j)) = 0 by 7.5(b).

(c) is clear. On rings F₀ is the map g with g(q) = q^p and g(X_j) = X_j^p that is A-linear and lifts R^(1) → R, so it is F. ∎

So v(X) is the analogue of [K1, §6.2]. The ring of v(X) is that of X, but it is regarded as a prism over R^(1). Without the twist there is no map R → T/p, only R → T/K.

### The comparison theorem

**12.8 (key lemma: adjoining p-th roots).** For b ≥ 0 let E_b = S^(1) ⊔ v(D_b), the coproduct in 𝒞^(1), which exists and is flat over v(D_b) by 7.6(c) and 10.9(a). Let E_{−1} = S^(1). So maps E_b → Y are pairs of a relative framing of Y, which we call the *first framing*, and a map v(D_b) → Y. For b ≥ −1 let

  ι_b: E_b → v(D_{b+1})

be the map that is given by v(σ₀) on S^(1), and on v(D_b) by v of the map D_b → D_{b+1} with σ_i ↦ σ_{i+1}. So ι_{−1} = F.

For 0 ≤ i ≤ b + 1 let ε^i: E_b → E_{b+1} be the identity on S^(1) and v(∂^i) on v(D_b), where ∂^i: D_b → D_{b+1} is the i-th coface, which leaves out σ_i. For b = −1 it is the inclusion S^(1) → E₀.

(a) Let b ≥ 0. In the ring of D_{b+1} let w_j ∈ 1 + K be the elements with s₀ = s₁·w, and y_j = t_{0,j} for j ∈ N′. Through ι_b the ring of D_{b+1} is modulo p^m free over the ring of E_b, with the basis

  w^e y^{e′} = ∏ w_j^{e_j} ∏ y_j^{e′_j}, 0 ≤ e_j, e′_j < p, almost all 0.

(b) Let 𝓜 be a crystal of 𝒪/p^m-modules on 𝒞^(1). There are additive maps r_b: 𝓜(v(D_{b+1})) → 𝓜(E_b) for b ≥ −1 such that

- r_b∘ι_b = id,
- r_{b+1}∘v(∂^{i+1}) = ε^i∘r_b for 0 ≤ i ≤ b + 1.

*Proof.* (a) By 7.6(c) and 7.5(b) for the framing v(σ₀) of v(D_b), E_b is obtained from the prism of D_b by adjoining v_j ∈ 1 + (p) with δ(v_j) = 0 for j ∈ N, and x′_j ≡ t_{0,j}^p modulo p with δ(x′_j) = 0 for j ∈ N′. The first framing is (φ_*s₀·v, (x′_j)). Under ι_b the element t_{0,j} of D_b is mapped to t_{1,j}, and by 12.7(b) v_j ↦ w_j^p and x′_j ↦ y_j^p.

Let H be the p-completion of E_b[w_j, y_j]/(w_j^p − v_j, y_j^p − x′_j), where E_b stands for its ring. Modulo p^m it is free over E_b with the basis in (a). So it has no p-torsion. There is a lift φ of the Frobenius on H that extends the one on E_b, with w_j ↦ w_j^p and y_j ↦ y_j^p. It is well defined, because φ(v_j) = v_j^p and φ(x′_j) = x′_j^p. So H is a δ-ring, and δ(w_j) = δ(y_j) = 0. The w_j are units. We show that H is the ring of D_{b+1}.

The map ι_b extends to H → D_{b+1}, w_j ↦ w_j, y_j ↦ y_j. In the other direction, by 12.6(b) and symmetry, the ring of D_{b+1} is the p-completion of D_b⟨w_j − 1, y_j − t_{1,j}⟩, over the map D_b → D_{b+1} with σ_i ↦ σ_{i+1}. In H we have (w_j − 1)^p ≡ w_j^p − 1 = v_j − 1 ≡ 0 and (y_j − t_{0,j})^p ≡ x′_j − t_{0,j}^p ≡ 0 modulo p. By 12.3(b) these elements have divided powers in H. So there is a map of D_b-algebras D_{b+1} → H with w_j ↦ w_j and y_j ↦ y_j, and it commutes with φ. The composite D_{b+1} → H → D_{b+1} is the identity on D_b, the w_j and the y_j, so it is the identity. The composite H → D_{b+1} → H is the identity on w_j and y_j, on D_b, and on v_j = w_j^p and x′_j = y_j^p. So it is the identity on E_b, by the universal property 7.1(a), and on H.

(b) As 𝓜 is a crystal, 𝓜(v(D_{b+1})) is the base change of 𝓜(E_b) along ι_b. For b ≥ 0 it is ⨁ w^e y^{e′}·𝓜(E_b) by (a). Let r_b be the projection to the coefficient of 1. For b = −1 let r_{−1} be the projection given by 12.2(d), with the kernel Σ_m ⊗ 𝓜(S^(1)). The first property holds by definition.

*The second property for b ≥ 0.* The maps ε^i and v(∂^{i+1}) commute with ι_b and ι_{b+1}. So v(∂^{i+1}) is semilinear over ε^i, and we have to find the images of the basis elements. As ∂^{i+1} fixes σ₀, it fixes y_j. For i ≥ 1 it also fixes σ₁, so w_j ↦ w_j. For i = 0 it maps σ₁ to σ₂. As s₀ = s₂·(w·w′) with s₁ = s₂·w′, we get w_j ↦ w_jw′_j, and w′_j is a unit that is the image under ι_{b+1} of an element of the ring of D_{b+1}, hence of E_{b+1}. So w^e y^{e′} is mapped to a unit of E_{b+1} times w^e y^{e′}, and the coefficient of 1 is preserved.

*The case b = −1, i = 0.* The module 𝓜(v(D₀)) is generated over R̃^(1) by the q X^{e′} ⊗ x, with q ∈ P, 0 ≤ e′_j < p and x ∈ 𝓜(S^(1)). If χ(q) ∈ pG and e′ = 0, this is ι_{−1} of an element of 𝓜(S^(1)), by 12.2(b), and the claim follows from r₀ι₀ = id and v(∂¹)ι_{−1} = ι₀ε⁰. Otherwise r_{−1} maps it to 0. Its image under v(∂¹) is α(s₀(q))·y^{e′} ⊗ x in the ring of D₁. Let χ(q) = ∑ χ_j b_j and χ_j = e_j + pk_j with 0 ≤ e_j < p. Then

  α(s₀(q)) = α(s₁(q))·∏ w_j^{χ_j} = α(s₁(q))·∏ (w_j^p)^{k_j}·w^e,

and α(s₁(q)) and the w_j^p are images of elements of E₀. So the image lies in w^e y^{e′}·𝓜(E₀), and (e, e′) ≠ 0. Hence r₀ maps it to 0. ∎

**12.9 (theorem: the crystalline comparison).** Let B, f: P₀ → P and R be as in 12.1, with (P2) and (P3), let m ≥ 1, and let 𝓜 be a crystal of 𝒪/p^m-modules on 𝒞^(1) = 𝒞((R^(1), P)/B^φ). The maps F_n of 12.7(c) give a quasi-isomorphism

  F_•: C(S^(1), 𝓜) → C(v(D_•), 𝓜), where C(v(D_•), 𝓜) is 𝓜(v(D₀)) → 𝓜(v(D₁)) → ….

Let 𝓜^cr be the crystal on 𝒞rys_m with 𝓜^cr(S_m^(n)) = 𝓜(v(D_n)). Then

  Hⁱ(𝒞((R^(1), P)/B^φ), 𝓜) ≅ Hⁱ_crys((R, P)/(A/p^m, P₀), 𝓜^cr) for all i ≥ 0.

For 𝓜 = 𝒪/p^m the crystal 𝓜^cr is the structure sheaf 𝒪. For an A/p^m-module L and 𝓜 = L ⊗_A 𝒪 it is L ⊗_A 𝒪.

*Proof.* *The crystal.* The rings of v(D_n) modulo p^m are those of S_m^(n), by 12.6(c), compatibly with all maps. So 𝓜(v(D₀)) is an R̃/p^m-module with a descent datum over the rings of S_m^(•), which is a crystal 𝓜^cr by 12.5(c). Its complex is C(v(D_•), 𝓜). With 10.9(a) for S^(1) and 12.5(c) the second claim follows from the first.

*Step 1: the sequence 0 → 𝓜(E_{−1}) → 𝓜(E₀) → 𝓜(E₁) → … with the differentials d = ∑_{i=0}^{b+1} (−1)^i ε^i on 𝓜(E_b) is exact.* For b ≥ 0 let τ_b: E_b → v(D_b) be the map given by v(σ₀) on S^(1) and the identity on v(D_b), and

  h_b = r_{b−1}∘τ_b: 𝓜(E_b) → 𝓜(E_{b−1}).

We have τ_{b+1}ε⁰ = ι_b for b ≥ −1: on S^(1) both are given by v(σ₀), and on v(D_b) both are v(∂⁰). Similarly τ_{b+1}ε^{i+1} = v(∂^{i+1})τ_b for b ≥ 0 and 0 ≤ i ≤ b, since ∂^{i+1} fixes σ₀. By 12.8(b) this gives

  h_{b+1}ε⁰ = r_bι_b = id, h_{b+1}ε^{i+1} = r_bv(∂^{i+1})τ_b = ε^i r_{b−1}τ_b = ε^i h_b.

So h_{b+1}d = id − d h_b for b ≥ 0, and h₀d = id for b = −1. This is a contraction.

*Step 2: a double complex.* For a, b ≥ 0 let K^{a,b} = 𝓜(S^(1),(a) ⊔ v(D_b)), with the coproduct in 𝒞^(1). Let d′ and d″ be the alternating sums of the cofaces in the directions a and b. The total complex has the differential d′ + (−1)^a d″ on K^{a,b}. Let

  K^{a,−1} = 𝓜(S^(1),(a)), K^{−1,b} = 𝓜(v(D_b)).

*For fixed a the sequence 0 → K^{a,−1} → K^{a,0} → K^{a,1} → … is exact.* For a = 0 this is step 1. In general S^(1),(a) ⊔ v(D_b) is the pushout of S^(1) → E_b along the cover p₀: S^(1) → S^(1),(a). So by 5.3(b) the sequence for a is the base change of that for a = 0 along the flat map of the rings modulo p^m.

*For fixed b the sequence 0 → K^{−1,b} → K^{0,b} → K^{1,b} → … is exact.* It is the sequence (A2) of 10.3 for the map v(D_b) → E_b, which is a cover by 7.6(c): the pushout of a + 1 copies of E_b over v(D_b) is S^(1),(a) ⊔ v(D_b). So 10.4(a) applies.

Hence the inclusions of the edges α: C(S^(1), 𝓜) → Tot K, into the K^{a,0}, and β: C(v(D_•), 𝓜) → Tot K, into the K^{0,b}, are quasi-isomorphisms.

*Step 3: βF_• and α are homotopic.* For a, b ≥ −1, not both −1, let

  e_{a,b}: S^(1),(a+b+1) → S^(1),(a) ⊔ v(D_b)

be the map whose a + b + 2 framings are the a + 1 framings of the first factor, followed by v(σ₀), …, v(σ_b). So e_{a,−1} = id and e_{−1,b} = F_b. For x ∈ 𝓜(S^(1),(n)) let k(x) ∈ ⨁_{a+b=n−1, a,b≥0} K^{a,b} have the components (−1)^a e_{a,b}(x). Let x ∈ 𝓜(S^(1),(n)) and a + b = n with a, b ≥ 0. The cofaces in dx leave out one of the n + 2 framings. Those that leave out one of the first a + 1 give d′, and the others d″ with the sign (−1)^{a+1}:

  e_{a,b}(dx) = d′(e_{a−1,b}(x)) + (−1)^{a+1}d″(e_{a,b−1}(x)).

Here d′ on K^{−1,b} and d″ on K^{a,−1} are the augmentations. The component of k(dx) + d(k(x)) in K^{a,b} is therefore

  (−1)^a d′(e_{a−1,b}(x)) − d″(e_{a,b−1}(x)) + [a ≥ 1](−1)^{a−1}d′(e_{a−1,b}(x)) + [b ≥ 1]d″(e_{a,b−1}(x)).

The terms cancel except for a = 0, where d′(F_b(x)) = βF_•(x) remains, and for b = 0, where −d″(x) = −α(x) remains. So kd + dk = βF_• − α. As α and β are quasi-isomorphisms, so is F_•. ∎

*Remarks.*

1. Only complexes of modules occur in the proof. No sheaf cohomology, derived category or tensor product of complexes is used. 10.5 and 12.5(c) give the interpretation by sites.
2. (P3)(ii) is used only for b = −1 in 12.8(b), that is for the decomposition 12.2(d). (P3)(i) is used there and for the flatness in 12.2(a).
3. *Coefficients.* In general 𝓜 ↦ 𝓜^cr is not an equivalence: for R = A/p and P = P₀ it is one, but already for the affine line over k the crystals 𝓜^cr have additional structure, since they are Frobenius pullbacks. We do not study its image.
4. *Other ideals.* In [BS, 5.2] and [K1, 6.1] R is smooth over A/𝔟 for an ideal 𝔟 ∋ p with divided powers, and not only for 𝔟 = (p). With a lift of (R, P) to a chart over A/p as in 12.1 the proof is the same, as K ⊆ K_T is all that is used. We do not need this case.

**12.10 (corollaries).** Let the assumptions be those of 12.9.

(a) *(Frobenius descent)* Let φ_A be flat. This holds for A = W(k) with k perfect, and for A = W(k)⟦u⟧ with φ(u) = u^p. Then

  Hⁱ(𝒞((R, P)/B), 𝒪/p^m) ⊗_{A,φ} A ≅ Hⁱ_crys((R, P)/(A/p^m, P₀), 𝒪).

Without flatness C(S, 𝒪/p^m) ⊗_{A,φ} A ≅ C(S^(1), 𝒪/p^m) → C(D_•, 𝒪/p^m) is a quasi-isomorphism of complexes.

(b) *(p-adic coefficients)* Let 𝓔 be a crystal in vector bundles on 𝒞^(1). Then F_•: C(S^(1), 𝓔) → C(v(D_•), 𝓔) is a quasi-isomorphism. The right side is the limit of the complexes that compute the Hⁱ_crys((𝓔/p^m)^cr), with surjective transition maps. So Hⁱ(𝒞^(1), 𝓔) is the log crystalline cohomology over A, defined as the cohomology of this limit.

(c) *(Frobenius)* F_• commutes with φ on C(S^(1), 𝒪) and on C(D_•, 𝒪). The second map induces the Frobenius of log crystalline cohomology.

*Proof.* (a) The first formula follows from the second one and 10.10(b), and the second is 10.10(a) with 12.9. For k perfect φ is bijective on W(k), and W(k)⟦u⟧ is free over itself through φ, with the basis 1, u, …, u^{p−1}.

(b) The maps of complexes modulo p^m are quasi-isomorphisms, so their cones K_m are exact. The transition maps K_{m+1} → K_m are surjective, and the cone for 𝓔 is the limit, as the values of 𝓔 are finite projective over p-complete rings. By the argument in the proof of 10.4(b) it is exact.

(c) The F_n are maps of δ-rings. The map φ: D_n → D_n lies over φ_A and over the Frobenius of (R, P), given by r ↦ r^p and q ↦ q^p, and it is compatible with the divided powers. So by functoriality it induces the Frobenius on crystalline cohomology, as in [BS, proof of 5.2]. ∎

**12.11 (the comparison map does not depend on the framing).** With the flat topology on 𝒯, in which X → X′ is a cover if T → T′ is completely faithfully flat, v induces for every crystal 𝓜 on 𝒞^(1) a map v^*: Hⁱ(𝒞^(1), 𝓜) → Hⁱ(𝒯, 𝓜∘v), and the u_m induce a map u^*: Hⁱ_crys(𝓜^cr) → Hⁱ(𝒯, 𝓜∘v). Both are isomorphisms, and (u^*)^{−1}v^* is the isomorphism in 12.9.

The sites 𝒞^(1), 𝒯 and 𝒞rys_m and the functors u_m and v are defined without a framing. So the isomorphism depends only on (R, P) over B, if 𝓜^cr is described by 𝓜^cr∘u_m = 𝓜∘v.

*Proof.* *Pushouts.* For a cover X → X′ and a map X → X″ the pushout in 𝒯 has the completed tensor product T of the rings, the ideal K generated by K′ and K″, and the pushforward of M_{X″}. By 12.3(d) K has divided powers. So the covers satisfy (K) of 10.1. v preserves these pushouts and maps covers to covers.

*Restriction along v.* So X ↦ 𝓖(v(X)) is a sheaf for every sheaf 𝓖 on 𝒞^(1). Let v(X) → Z be a cover in 𝒞^(1), with ring T → T′. Let X′ be the pushforward of X along (T, K) → (T′, KT′). Then KT′ has divided powers by 12.3(d), because it is generated by p and the γ_n(z), z ∈ K, and v(X′) ≅ Z under v(X), because φ_*g_*M = g_*φ_*M. So every cover of v(X) comes from one of X, and 𝓖 ↦ 𝓖∘v is exact on abelian sheaves. This gives the map v^*.

*Covering object.* We show that every X in 𝒯 has a cover X → X′ such that X′ has a framing. By 10.9(a) let s: P → M be a homomorphism with π∘s = id and s∘f = s_X, and let c_j be the elements of 7.5(b): s·w is of rank one if and only if φ(w_j) = (1 + pc_j)w_j^p for w_j = w(b_j). Let a_j ∈ T be lifts of ρ(x_j) for j ∈ N′. Define c′_j by 1 + pc′_j = (1 + pc_j)^p. By 7.1 there is a cover (T, (p)) → (E, (p)) with elements v_j ∈ 1 + pE with δ(v_j) = c′_jv_j^p, that is φ(v_j) = (1 + pc_j)^p v_j^p, and x′_j ≡ a_j^p modulo p with δ(x′_j) = 0. Let T′ be the p-completion of E[w_j, t_j]/(w_j^p − v_j, t_j^p − x′_j) with φ(w_j) = (1 + pc_j)w_j^p and φ(t_j) = t_j^p. This is well defined and lifts the Frobenius, and T′ is free over E modulo p^m. As in 12.8 w_j − 1 and t_j − a_j lie in K_{T′}. Let K′ be the ideal generated by K, γ_n(w_j − 1) and γ_n(t_j − a_j), n ≥ 1. By 12.3(d) it has divided powers. The pushforward X′ of X along (T, K) → (T′, K′) has the framing (s·w, (t_j)).

So D₀ satisfies (C3) of 10.5 by 12.6(a), and its coproducts are the D_n. The sheaf 𝓜∘v satisfies (A2), by 10.4(a) for 𝓜, since v preserves covers and pushouts. So Hⁱ(𝒯, 𝓜∘v) is the cohomology of C(v(D_•), 𝓜).

*The maps.* Let 𝓜 → 𝓘^• be an injective resolution. Evaluation of global sections at S^(1), and at v(D₀), gives a commutative square with the rows Γ(𝒞^(1), 𝓘^•) → Tot 𝓘^•(S^(1),(•)) and Γ(𝒯, 𝓘^•∘v) → Tot 𝓘^•(v(D_•)), and F_• as the right vertical map. Here it is used that F₀ is a map in 𝒞^(1). So v^* corresponds to F_•, and it is an isomorphism by 12.9.

For u^* take on 𝒞rys_m the topology in which only isomorphisms are covers; this does not change Hⁱ_crys(𝓜^cr), by remark 1 after 12.5. Then u_m induces a map to the cohomology of 𝒯 for the same topology, and from there to that for the flat topology. In the same way it corresponds to the identity of C(v(D_•), 𝓜) = C(S_m^(•), 𝓜^cr). ∎

*Remark (gluing).* For a formal scheme over A/p that has charts as in 12.1 locally, the local isomorphisms are therefore compatible with restriction to smaller open or étale subsets, and the map v^* exists without a chart. So the comparison can be glued from affine pieces. This requires 𝒯 and 𝒞rys_m for sheaves of monoids, as in sections 8, 9 and 11, and is not done here.

### The log de Rham complex

**12.12 (theorem).** Let N and N′ be finite, and let the assumptions be those of 12.1. Let ω_{R̃} be the free R̃-module with the basis dlog b_j (j ∈ N), dX_j (j ∈ N′), and d: R̃ → ω_{R̃} the continuous A-linear derivation with

  dq = q·dlog q for q ∈ P, where dlog q = ∑ χ_j dlog b_j if χ(q) = ∑ χ_jb_j.

Let ω^a = Λ^aω_{R̃}, and ω^• the complex with d(dlog b_j) = 0 and d(dX_j) = 0. Then for every A/p^m-module L

  Hⁱ_crys((R, P)/(A/p^m, P₀), L ⊗_A 𝒪) ≅ Hⁱ(L ⊗_A ω^•).

So the cohomology of 𝒞((R^(1), P)/B^φ) with coefficients in L ⊗_A 𝒪 is that of the log de Rham complex of R̃ over A.

*Proof.* On A ⊗_{ℤ[P₀]} ℤ[P][X] the derivation is defined by the grading, as χ = 0 on f(P₀), and it extends uniquely to the étale algebra Λ′ and to its completion. We have d² = 0, since this holds on Λ.

*The complexes ω^•_n.* For n ≥ 0 let ω_n be the free module over the ring of D_n with the basis dlog s_i(b_j), dt_{i,j} for 0 ≤ i ≤ n, and let d: D_n → ω_n be the continuous A-linear derivation that extends d on R̃ = D₀ for σ₀, with

  dw_i(b_j) = w_i(b_j)(dlog s_i(b_j) − dlog s₀(b_j)), dτ_{i,j} = dt_{i,j} − dt_{0,j}, dγ_e(z) = γ_{e−1}(z)dz

for z = W_{i,j}, τ_{i,j}. It is compatible with all maps D_n → D_{n′} of the cosimplicial object, where dlog s_i(b_j) ↦ dlog s_{θ(i)}(b_j) and dt_{i,j} ↦ dt_{θ(i),j}. This has to be checked on R̃, where it holds because derivations on étale algebras are determined by their restrictions to Λ, and on the W and τ, where it is clear, since the rings have no p-torsion. So L ⊗_A Λ^aω_n, a, n ≥ 0, is a double complex 𝒲^{a,n}, with the de Rham differential in a and the alternating sums of the cofaces in n. Its row a = 0 is C(D_•, L ⊗ 𝒪), and its column n = 0 is L ⊗_A ω^•.

*(i) For a ≥ 1 the row a is exact* (Stacks, Tags 07L9 and 07LA; [BdJ, 2.15, 2.17]). For a map α: [n] → {0, 1} of ordered sets let h_α be the D_n-linear endomorphism of ω_n that is the identity on dlog s_i(b_j) and dt_{i,j} if α(i) = 0, and 0 on them if α(i) = 1. For θ: [n′] → [n] we have θ∘h_{α∘θ} = h_α∘θ, where θ also denotes the induced map ω_{n′} → ω_n. So the h_α are a homotopy of cosimplicial groups between the identity (α = 0) and 0 (α = 1). The same holds for L ⊗ Λ^a(h_α), since Λ^a(0) = 0 for a ≥ 1. Homotopic maps of cosimplicial groups induce homotopic maps of the complexes.

*(ii) Every coface map D₀ → D_n induces an isomorphism Hⁱ(L ⊗ ω^•) → Hⁱ(L ⊗ ω^•_n), and all n + 1 of them the same.* As w_i(b_j) is a unit, ω_n has over D_n also the basis dlog s₀(b_j), dt_{0,j}, dW_{i,j}, dτ_{i,j}. So modulo p^m, ω^•_n is the tensor product over A of ω^• with the complexes A⟨z⟩ → A⟨z⟩dz for z = W_{i,j}, τ_{i,j}. In each of them γ_e(z) ↦ γ_{e−1}(z)dz is a bijection of the bases for e ≥ 1, so A → (A⟨z⟩ → A⟨z⟩dz) is a homotopy equivalence over A. Hence the map for σ₀ induces an isomorphism, also after tensoring with L. Its inverse is induced by the codegeneracy D_n → D₀ with all σ_i ↦ σ₀. This is a left inverse of all n + 1 coface maps, so they all induce the same isomorphism.

*Conclusion.* Let Tot be the total complex. The subcomplex of the terms with a ≥ 1 is exact by (i), so Tot → C(D_•, L ⊗ 𝒪) is a quasi-isomorphism. The subcomplex of the terms with n ≥ 1 is exact too: by (ii) the cohomology of the columns n = 1, 2, 3, … is a fixed group in each degree, and the maps between them are alternating sums of n + 2 identities from n to n + 1, so id for n = 1, 0 for n = 2, id for n = 3, and so on. So Tot → L ⊗ ω^• is a quasi-isomorphism. With 12.5(c) this is the first claim, and 12.9 for 𝓜 = L ⊗_A 𝒪 gives the last one. ∎

**12.13 (corollary: dimension and base change).** Let N and N′ be finite and g = |N| + |N′|. Write C^(1)_m = C(S^(1), 𝒪/p^m).

(a) Hⁱ(C^(1)_m ⊗_A L) = 0 for all i > g and all A/p^m-modules L. In particular Hⁱ(𝒞^(1), 𝒪/p^m) = 0 for i > g, and Hⁱ(𝒞^(1), 𝒪) = 0 for i > g.

(b) The complex Z_m: C⁰ → … → C^{g−1} → Ker(C^g → C^{g+1}), for C = C^(1)_m, consists of flat A/p^m-modules, and Z_m ⊗_A L → C^(1)_m ⊗_A L is a quasi-isomorphism for all L. So for every map B^φ → B′ of charted log prisms with section, the complex of the base change of S^(1) to B′ represents the derived base change of C^(1)_m along A/p^m → A′/p^m.

(c) If φ_A is flat, (a) and (b) hold for C(S, 𝒪/p^m) and 𝒞((R, P)/B).

*Proof.* (a) C^(1)_m ⊗_A L is the complex C(S^(1), L ⊗_A 𝒪), as the crystal L ⊗_A 𝒪 has these values. So this is 12.9 with 12.12, since ω^i = 0 for i > g. For 𝒪 we use 12.10(b): C(v(D_•), 𝒪) → lim Tot_m ← ω^•, where Tot_m is the total complex in 12.12 for L = A/p^m. All transition maps are surjective, so these limits of quasi-isomorphisms are quasi-isomorphisms.

(b) Put Zⁱ = Ker(Cⁱ → C^{i+1}). The terms Cⁱ are flat over A/p^m by 10.10(a). By (a) for L = A/p^m the sequences 0 → Zⁱ → Cⁱ → Z^{i+1} → 0 are exact for i ≥ g. Let i > g. The kernel of Cⁱ ⊗ L → C^{i+1} ⊗ L is by (a) the image of C^{i−1} ⊗ L, which is that of Zⁱ ⊗ L, and this is the kernel of Cⁱ ⊗ L → Z^{i+1} ⊗ L. So Z^{i+1} ⊗ L → C^{i+1} ⊗ L is injective, and the sequence for i + 1 gives Tor₁(Z^{i+2}, L) = 0 for all L. So Zⁱ is flat for i ≥ g + 3. The kernel of a surjection of flat modules is flat, so Zⁱ is flat for all i ≥ g, going down. Then the sequences stay exact after ⊗ L, which gives the quasi-isomorphism. The last statement is 10.10(a), since tensor products with bounded complexes of flat modules are derived.

(c) φ: A/p^m → A/p^m is flat and a homeomorphism on spectra, as the Frobenius of A/p is, so it is faithfully flat. Let L be an A/p^m-module and L′ = L ⊗_{A,φ} A. By 10.10(a) C(S, 𝒪/p^m) ⊗_A L, tensored with A along φ, is C^(1)_m ⊗_A L′. So (a) for L′ gives Hⁱ(C(S, 𝒪/p^m) ⊗_A L) = 0 for i > g. The proof of (b) uses only (a) and the flatness of the terms. ∎

This proves, for prisms with the ideal (p), what is said in the remark after 10.10. For other prisms it needs the Hodge–Tate comparison.

### Tests, literature and the plan for Lean

**12.14 (tests).**

1. *Trivial log structures.* Let P₀ = P = {1}, N = ∅. Then A is any p-complete δ-ring without p-torsion, R is any algebra that is étale over a polynomial ring over A/p, and 𝒞((R, P)/B) is 𝒫(R/A). Étale algebras over (A/p)[X_j] lift to Λ, locally on the spectrum. 12.9 is [BS, 5.2] for these R, and 12.12 says that prismatic cohomology of R^(1) is the de Rham cohomology of the lift.
2. *The base.* For P = P₀, N = N′ = ∅ and Λ′ = A we have R̃ = A, and all S^(1),(n) and D_n have the ring A. Both sides are A/p^m in degree 0.
3. *The smallest case with a differential.* Let A = W(k), P₀ = {1}, P = ℤ, so R = k[T^{±1}] with the trivial log structure given by a chart of units. In degree 0 modulo p the log de Rham complex has the kernel k[T^{±p}], which is F(R^(1)), and the cokernel of d is k[T^{±p}]dlog T. On the prismatic side the class that corresponds to dlog T is that of z, where v = 1 + pz is the element of S^(1),(1) with p₁(T) = v·p₀(T). It is a cocycle modulo p as in test 4 of 10.11. Its image under F₁ is ((1 + W)^p − 1)/p ∈ D₁, which modulo p is ∑_{0<i<p} (−1)^{i−1}Wⁱ/i + (p − 1)!γ_p(W). This is log(1 + W) = ∑_{i≥1} (−1)^{i−1}(i − 1)!γ_i(W) modulo p, and its differential is dlog(1 + W) = dlog s₁ − dlog s₀, with s_i = s_i(b). So in the double complex of 12.12 it corresponds to dlog T, up to the sign.
4. *Cartier type is needed.* Let P₀ = ℕ → P = ℕ², 1 ↦ e₁ + pe₂, and let u = a₀(1) be no unit modulo p. Then G ≅ ℤ with χ(e₁) = −p and χ(e₂) = 1, so (P2) and (P3)(i) hold. (P3)(ii) fails for e₁: if e₁ = pq₁ + n(e₁ + pe₂), then the first coordinates give n = 1, and the second ones give a contradiction. Take Λ′ = Λ and N′ = ∅. The element T₁ ∈ R̃/p is in the kernel of D₀/p → D₁/p, because p₁(T₁) = w^{−p}p₀(T₁) and w^p ≡ 1 modulo p. So it is a class in H⁰_crys. It is not in the image of F: the part of R̃/p of degree −p is free over A/p on T₁, and the part of the image of F is generated by F(T₁T₂^{p−1}) = T₁^pT₂^{p(p−1)} = u^{p−1}T₁. So F_• is not surjective on H⁰, and the theorem is false for this chart. This is a semistable equation u = T₁T₂^p with a component of multiplicity p. For 1 ↦ e₁ + ke₂ with any k ≥ 2 (P3)(ii) fails as well, for the element ce₁ + (kc − p)e₂, where c < p is the smallest integer with kc ≥ p.
5. *The special fibre of a semistable scheme.* Let k be a perfect field, A = W = W(k), P₀ = ℕ with a₀(1) = 0, and P = ℕ^d as in example 2 of 12.1. Then R is étale over k[T₁, …, T_d]/(T₁⋯T_m), and B is the base change of the Breuil–Kisin log prism along u ↦ 0, as in the example in 10.9. 12.10(a) says that φ_W^*Hⁱ(𝒞((R, P)/B), 𝒪/p^m) is the log crystalline cohomology of R over W/p^m with the log structure 1 ↦ 0. This is Hyodo–Kato cohomology. It is computed by the complex ω^• of W[T]/(T₁⋯T_m), with dlog T₁ + … + dlog T_m = 0.
6. *The twist.* In 12.6 the map R → T/K does not lift to T/p in general. For X = D₁ over the affine line, K contains W or τ, and the two maps p₀, p₁: R → D₁/p are different. Only after Frobenius do they agree, by 12.3.

**12.15 (relation to the literature).** For trivial log structures and R smooth over A/𝔟 the comparison is [BS, 5.2], and for log structures of Cartier type it is [K1, 6.1 and 6.3], where the lift of the chart is a hypothesis as in 12.1. The objects of 𝒯 are the δ_log-PD triples of [K1, 6.4] over a chart, v is the functor of [K1, §6.2], and 12.3 is [BS, 2.35]. The proof of 12.9 is different. In the literature both sides are computed with large free δ-algebras, and the comparison of the two complexes uses that they differ by base change along the relative Frobenius of a cosimplicial ring ([BS, 5.4], [K1, B.3]). [BS, after 5.4] says that it is desirable to have a better proof of that lemma. Here framings with δ = 0 are used from the start. Then the two complexes are two edges of one double complex, and its exactness is the contraction in step 1. The decomposition by exponents modulo p is the one in [K1, Appendix B].

*Not contained in this section:* the comparison of 𝒞rys_m with the log crystalline site of sheaves of monoids (remark 2 after 12.5); gluing (the remark after 12.11); multiplicative structures; the Hodge–Tate comparison and the image of φ; the monodromy operator; prisms with I ≠ (p), for which one first has to pass to a prism with the ideal (p), for example from W(k)⟦u⟧ to the divided power ring of (E).

**12.16 (plan for Lean).** Nothing in this section is formalized. In the version of Tau Ceti that this library uses, and in its main branch on 2027-01-01, there are divided powers, divided power schemes and divided power envelopes for p-adic rings, but no crystalline site, no crystals on it and no prismatic cohomology with a comparison. The comparison is planned there in [I, §§1.13, 1.14] and [IV, §§8.30 to 8.35].

| Part | Content | Uses | Roadmap of Tau Ceti |
|---|---|---|---|
| 1 | 12.3; no log structures | δ-rings, `DividedPowers` of Mathlib | [I], §0 |
| 2 | 12.2(a), (b), (d): Cartier type and the decomposition; no prisms | `RelativeGroupBasis`, étale algebras | CrystallineCohomology, CR.5:log-algebra; [IV], §8.32 |
| 3 | steps 2 and 3 of 12.9 as a statement on double complexes with two augmentations; no rings | `Sites/CechNerve` | none (homological algebra) |
| 4 | 12.4, 12.5 | 6.3, 6.4 for an ideal K; 10.5 | CrystallineCohomology, CR.1.1, CR.1.2 |
| 5 | 12.6, 12.7 | parts 1 and 4, 10.9, 10.10 | [IV], §§8.30, 8.33 |
| 6 | 12.8, 12.9, 12.10 | parts 1 to 5 | [IV], §8.34; [I], §1.14 |
| 7 | 12.12, 12.13 | part 4 | CrystallineCohomology, CR.2.2 |
| 8 | 12.11 | parts 5 and 6 | [IV], §8.33 |

Parts 1, 2 and 3 do not depend on each other or on the rest. The theorem needs parts 1 to 6. What is expected to be replaced by Tau Ceti is part 4, when its crystalline site exists; the rest uses only the statement of 12.5.
