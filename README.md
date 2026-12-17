# Smooth space curves with no embedded lifting to characteristic zero

**Proof of Conjecture C of Ellia and Hartshorne**

Matthieu Rambaud (heavily AI-assisted) · 16 December 2026

[Paper (PDF)](pdf/ellia_hartshorne_C.pdf) · [LaTeX source](pdf/ellia_hartshorne_C.tex) · [Lean statement](Challenge.lean) · [Proof](Solution.lean)

## Corollary 2 is the selected Lean theorem

For every prime $p$ there is a nonempty smooth geometrically integral curve
$i:C\hookrightarrow\mathbf P^3_{\mathbf F_p}$ with the following property.
For **every** field extension $K/\mathbf F_p$ and **every** characteristic-zero
local integral domain $R$ with a surjection $R\twoheadrightarrow K$, no closed
subscheme of $\mathbf P^3_R$ flat over $R$ has special fibre the embedded curve
$i_K$. There is no Noetherian hypothesis or restriction on ramification.

**Why this proves Conjecture C.** [Ellia and Hartshorne, §3, p. 75](https://books.google.fr/books?id=KI7AcWnNOA4C&pg=PA75)
ask for such an example over some field of each positive characteristic.
Take $k=\mathbf F_p$. If a flat embedded family over an integral scheme $T$
of generic characteristic zero had fibre $C$ at $t$ with $\kappa(t)=k$,
pull it back to $\operatorname{Spec}\mathcal O_{T,t}$. This local domain embeds
in the characteristic-zero function field of $T$ and has residue field $k$.
The pullback contradicts Corollary 2 with $K=k$.
[SchemeComparison.lean](SchemeComparison.lean) proves this implication in
`HartshorneC.geometric_conjectureC`.

[Challenge.lean](Challenge.lean) states `HartshorneC.prime_field_no_local_lift`
using Mathlib alone. [Solution.lean](Solution.lean) proves it. This is the
single declaration selected by [comparator.json](comparator.json).
The map `red : R →+* K` is a ring homomorphism. Surjectivity identifies
$K$ with $R/\mathfrak m_R$. The generic fibre is over $\operatorname{Frac}(R)$.
The Cartesian square in `HasFlatEmbeddedLift` specifies the special fibre
inside the given projective space, including its embedding.

## Theorem 1 and Proposition 3

**Theorem 1** places the Hilbert point of the same prime-field curve outside
the closure of the characteristic-zero fibre. Every irreducible component
through it therefore lies over $p$. The curve continues to admit no embedded
lifting over any integral base of generic characteristic zero after every
field extension. The latter assertion is
[`prime_field_no_scheme_lift`](SchemeComparison.lean).

**Proposition 3** gives six equivalent tests for a curve embedded in
$\mathbf P^3_k$ in positive characteristic. All families in the tests are
flat and preserve the embedding.

1. The curve lifts over an integral scheme of generic characteristic zero with residue field $k$ at the specified point.
2. The same holds after some field extension $K/k$, with residue field $K$.
3. After some such extension it lifts over a characteristic-zero local domain with residue field $K$.
4. It lifts over a Noetherian local domain of characteristic zero with residue field exactly $k$.
5. After some such extension it lifts over a discrete valuation ring of characteristic zero with residue field $K$.
6. Its Hilbert point lies in the closure of the characteristic-zero fibre.

[Comparison.lean](Comparison.lean) proves a more general obstruction in
`prime_field_hilbert_obstruction`. In any flat embedded family over a locally
Noetherian scheme, a point with this fibre lies outside the closure of the
characteristic-zero points. Apply this to the universal family for Theorem 1.

The six equivalences in `comparison` use the additional classification property
in `HilbertSchemeAt`. It supplies classifying maps for finitely presented flat
families over local rings with the given special fibre. The existence of the
representing Hilbert scheme is taken as background.
[Horizontal.lean](Horizontal.lean) and [ChartComparison.lean](ChartComparison.lean)
give the argument on an affine neighbourhood. [GlobalChart.lean](GlobalChart.lean)
identifies its closure test with the one on the whole scheme.
The proof of Corollary 2 and its implication to Conjecture C use no such hypotheses.

## How the curve records the obstruction

1. **Incidences.** The trace pairing on $\mathbf F_{p^3}$ encodes the projective
   plane over $\mathbf F_p$. Two families of lines in three-space meet according
   to this incidence relation. Frobenius permutes each family, so their unions
   $A$ and $B$ descend separately to the prime field.
   See [the configuration](HartshorneC/FullCubicConfiguration.lean) and
   [descent](HartshorneC/IncidencePrimeArrangementIdealDescent.lean).
2. **A single curve.** On a smooth surface containing both unions, choose a
   smooth member of $|nH+A-B|$ for large $n$, with $H$ a hyperplane section.
   [Surface estimates](HartshorneC/FullSurfaceUniform.lean) and
   [geometric connectedness](HartshorneC/FullPrimeCurveConnected.lean) enter
   [the prime-field construction](HartshorneC/FullPrimeCurveExistence.lean).
3. **Recovery.** A lifting would recover the surface and a lift of the
   difference of the two divisors. A quadratic calculation at their crossings
   [recovers the two families](HartshorneC/FullRatioRecovery.lean) to sufficient
   precision. [The lifted incidences](HartshorneC/PrimePlaneExtensionTrunc.lean)
   force $p$ to vanish in a quotient where it is still nonzero.
4. **Arbitrary bases.** [ElliaHartshorneC.lean](ElliaHartshorneC.lean)
   descends a hypothetical flat embedded lift to a finite stage and controls
   its residue field. [LocalComparison.lean](LocalComparison.lean) also gives
   the equivalence of the local-domain and discrete valuation tests.

## Reproducing the proof

Install [elan](https://github.com/leanprover/elan) and use the committed
toolchain and Lake manifest. The first build includes a substantial part of
[Stacks](https://github.com/AxiomMath/Stacks/tree/0fda22615cc667db43a1f335ab21abba659c976e)
alongside [Mathlib](https://github.com/leanprover-community/mathlib4/tree/6b934b0b2183659763bd0716608b0d4dd9a81cb4).

```sh
lake build
python3 scripts/audit.py
```

For the selected proof alone, run `lake build Solution`. The separate
Challenge module contains one deliberate `sorry` for Comparator. The
[audit](scripts/audit.py) checks that the proof does not import it, compares
the definitions and theorem text, and requests Lean's transitive axiom reports.
The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

To compare the elaborated statements and replay the proof locally, run the following commands after a build. Allow several gigabytes for the temporary exports. The export list includes the theorem, permitted axioms and the kernel constants required by [the pinned Lake Comparator](https://github.com/leanprover/lean4/blob/v4.37.0-rc1/src/lean/lake/Lake/CLI/Check.lean#L633-L693).

```sh
out=$(mktemp -d)
for file in Challenge Solution; do
  lake env leanexport "$file" -- Quot Quot.mk Quot.lift Quot.ind \
    HartshorneC.prime_field_no_local_lift propext Quot.sound Classical.choice \
    Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble \
    Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList \
    Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam \
    semiOutParam outParam > "$out/$file.ndjson"
done
lake comparator --config comparator.json \
  --challenge-from-export "$out/Challenge.ndjson" \
  --solution-from-export "$out/Solution.ndjson"
lake env con-ron --verified --jobs=8 "$out/Solution.ndjson"
```

These commands use local exports. Palomar builds and protects its own copies independently.

## Authorship and license

Matthieu Rambaud directed the research. OpenAI Codex and delegated agents
assisted with the mathematics, formalization, exposition and verification.
See [formalization.yaml](formalization.yaml) for sources and review status.

Released under the [Apache License 2.0](LICENSE).
