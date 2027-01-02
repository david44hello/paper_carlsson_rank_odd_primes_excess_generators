-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CarlssonExcess.Defs

@[expose] public section
noncomputable section

namespace CarlssonExcess

open Module MeasureTheory

/-- **Lemma 4.6 (`nest:dual`).**
Over an algebraically closed field `k`, for finite-dimensional `k`-vector spaces `D` and `Y`,
a commuting `k`-linear action `act : D →ₗ[k] End k Y`, and a finite family `X : ι → Submodule k Y`
of `D`-invariant submodules, there exists a single linear functional `φ : Dual k Y` such that for
every `i`, the subspace `H = {d ∈ D | ∀ x ∈ X i, φ (act d x) = 0}` has codimension at most
`dim (X i)`, satisfies `act d₁ (act d₂ x) = 0` for all `d₁, d₂ ∈ H` and `x ∈ X i`, and is
order-reversing in `X i`. -/
theorem nest_dual {k D Y ι : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    [Fintype ι]
    (act : D →ₗ[k] Module.End k Y)
    (hcomm : ∀ d₁ d₂ : D, act d₁ * act d₂ = act d₂ * act d₁)
    (X : ι → Submodule k Y)
    (hinv : ∀ i (d : D), ∀ y ∈ X i, act d y ∈ X i) :
    ∃ φ : Module.Dual k Y,
      ∀ i : ι,
        let H : Submodule k D :=
          { carrier := {d : D | ∀ x ∈ X i, φ (act d x) = 0}
            add_mem' := fun {a b} ha hb x hx =>
              (congrArg φ ((congrFun (congrArg DFunLike.coe (map_add act a b)) x).trans
                (LinearMap.add_apply (act a) (act b) x))).trans
                ((map_add φ (act a x) (act b x)).trans
                  ((congrArg₂ (· + ·) (ha x hx) (hb x hx)).trans (add_zero 0)))
            zero_mem' := fun x _ =>
              (congrArg φ ((congrFun (congrArg DFunLike.coe (map_zero act)) x).trans
                (LinearMap.zero_apply x))).trans (map_zero φ)
            smul_mem' := fun c {a} ha x hx =>
              (congrArg φ ((congrFun (congrArg DFunLike.coe (map_smul act c a)) x).trans
                (LinearMap.smul_apply c (act a) x))).trans
                ((map_smul φ c (act a x)).trans
                  ((congrArg (c • ·) (ha x hx)).trans (smul_zero c))) }
        Module.finrank k (D ⧸ H) ≤ Module.finrank k (X i) ∧
        (∀ d₁ ∈ H, ∀ d₂ ∈ H, ∀ x ∈ X i, act d₁ (act d₂ x) = 0) ∧
        (∀ j : ι, X i ≤ X j → ∀ d : D, (∀ x ∈ X j, φ (act d x) = 0) → d ∈ H) := by
  sorry

/-- **Lemma 5.4 (`subg:group`).**
For a prime `p`, `E = (ℤ/p)^h`, a finite-dimensional `ZMod p[E]`-module `Y`, width `w ≥ 1`,
index `u`, and any `ZMod p`-subspace `X ≤ Y[u] = J^u Y / J^(u+w) Y`, let `Z ≤ Y[u+1]` be the
span of `(g - 1) x` for `g ∈ E` and `x ∈ X`. Then there exists a subgroup `G ≤ E` of codimension
at most `dim Z` such that `J_G^2 X = 0` in `Y[u+2]`. -/
theorem subg_group {p h : ℕ} [Fact p.Prime]
    {Y : Type*} [AddCommGroup Y] [Module (ZMod p) Y]
    [Module (GroupAlg (ZMod p) p h) Y]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) Y]
    [FiniteDimensional (ZMod p) Y]
    (u w : ℕ) (_hw : 1 ≤ w)
    (X : Submodule (ZMod p) (ShiftQuot p h Y u w)) :
    let Z : Submodule (ZMod p) (ShiftQuot p h Y (u + 1) w) :=
      Submodule.span (ZMod p)
        {z | ∃ g : ElemAb p h, ∃ x ∈ X, z = shiftDiff Y u w g x}
    ∃ G : Submodule (ZMod p) (ElemAb p h),
      Module.finrank (ZMod p) (ElemAb p h ⧸ G) ≤ Module.finrank (ZMod p) Z ∧
      ∀ g₁ ∈ G, ∀ g₂ ∈ G, ∀ x ∈ X,
        shiftDiff Y (u + 1) w g₁ (shiftDiff Y u w g₂ x) = 0 := by
  sorry

/-- **Theorem 6.1 (`jres:short`, Modular Subgroup Restriction Theorem).**
For a prime `p`, `E = (ℤ/p)^h`, any finite-dimensional `ZMod p[E]`-module `B`, and positive
integers `d, w, T` with `1 ≤ d`, `1 ≤ w`, and `2 ≤ T < p`, put
`ρ = d * ((w + 1) / T + T * (T - 1) / p^d)` and `f = 2 * ⌈p / w⌉ + 5 * (2T - 1)`.
Then there exists a subgroup `H ≤ E` with `codim H ≤ ρ * dim B` and `J_H^f B = 0`. -/
theorem jres_short {p h : ℕ} [Fact p.Prime]
    {B : Type*} [AddCommGroup B] [Module (ZMod p) B]
    [Module (GroupAlg (ZMod p) p h) B]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) B]
    [FiniteDimensional (ZMod p) B]
    (d w T : ℕ) (hd : 1 ≤ d) (hw : 1 ≤ w) (hT1 : 2 ≤ T) (hTp : T < p) :
    let ρ : ℝ := (d : ℝ) * (((w + 1 : ℝ) / (T : ℝ)) + ((T * (T - 1) : ℝ) / ((p : ℝ) ^ d)))
    let f : ℕ := 2 * Nat.ceil ((p : ℝ) / (w : ℝ)) + 5 * (2 * T - 1)
    ∃ H : Submodule (ZMod p) (ElemAb p h),
      (Module.finrank (ZMod p) (ElemAb p h ⧸ H) : ℝ) ≤
        ρ * (Module.finrank (ZMod p) B : ℝ) ∧
      ((subgroupAugIdeal (ZMod p) p h H) ^ f) •
        (⊤ : Submodule (GroupAlg (ZMod p) p h) B) = ⊥ := by
  sorry

/-- **Lemma 6.2 (`jres:minor`).**
For a prime `p`, a finite field `K / ZMod p` of cardinality `p^d` (`d ≥ 1`), a finite-dimensional
`ZMod p[E]`-module `B`, and `2 ≤ T < p`, there exists `x ∈ augIdeal K p h` such that for all
`1 ≤ l < T`, `rankPow K B x l ≤ genericRankPow p h B l` and
`2 * p^d * ∑_{1 ≤ l < T} (genericRankPow p h B l - rankPow K B x l) ≤ dim B * T * (T - 1)`. -/
theorem jres_minor {p h : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]
    {B : Type*} [AddCommGroup B] [Module (ZMod p) B]
    [Module (GroupAlg (ZMod p) p h) B]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) B]
    [FiniteDimensional (ZMod p) B]
    (d T : ℕ) (hd : 1 ≤ d) (hcard : Fintype.card K = p ^ d)
    (hT1 : 2 ≤ T) (hTp : T < p) :
    ∃ x ∈ augIdeal K p h,
      (∀ l ∈ Finset.Ico 1 T, rankPow K B x l ≤ genericRankPow p h B l) ∧
      2 * p ^ d * ∑ l ∈ Finset.Ico 1 T, (genericRankPow p h B l - rankPow K B x l) ≤
        Module.finrank (ZMod p) B * T * (T - 1) := by
  sorry

/-- **Lemma 6.3 (`jres:small`).**
For a prime `p`, a finite extension `K / ZMod p` of degree `d`, a finite-dimensional
`ZMod p[E]`-module `B`, `1 ≤ l < p`, and `x ∈ augIdeal K p h`, there exists a subgroup `H ≤ E`
of codimension at most `2 * d * (genericRankPow p h B l - rankPow K B x l)` such that every
product of five operators `actMultSpace K B x (augDiff K p h (g i)) l` with `g i ∈ H` vanishes
on `MultSpaceExt K B x l`. -/
theorem jres_small {p h : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K] [FiniteDimensional (ZMod p) K]
    {B : Type*} [AddCommGroup B] [Module (ZMod p) B]
    [Module (GroupAlg (ZMod p) p h) B]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) B]
    [FiniteDimensional (ZMod p) B]
    (d l : ℕ) (hd : Module.finrank (ZMod p) K = d)
    (hl1 : 1 ≤ l) (hlp : l < p)
    (x : GroupAlg K p h) (hx : x ∈ augIdeal K p h) :
    ∃ H : Submodule (ZMod p) (ElemAb p h),
      Module.finrank (ZMod p) (ElemAb p h ⧸ H) ≤
        2 * d * (genericRankPow p h B l - rankPow K B x l) ∧
      ∀ g : Fin 5 → ElemAb p h, (∀ i, g i ∈ H) →
        (List.ofFn (fun i => actMultSpace K B x (augDiff K p h (g i)) l)).prod = 0 := by
  sorry

/-- **Corollary 6.5 (`jres:numeric`, finite-prime parameter verification).**
For every integer `p ≥ 32000` with `P = p - 1`, choosing `d = 3`, `w = 10`, `T = ⌊p / 60⌋`,
`c = ⌈P / 8⌉`, and `u = 0` yields `2 ≤ T < p`, `3 ≤ c`, `ρ * p < 2000`, `2 * ρ * P ≤ c`, and
`2 * c + 2 * f ≤ P`. -/
theorem jres_numeric_finite (p : ℕ) (hp : 32000 ≤ p) :
    let P : ℕ := p - 1
    let d : ℕ := 3
    let w : ℕ := 10
    let T : ℕ := p / 60
    let c : ℕ := (P + 7) / 8
    let ρ : ℝ := (d : ℝ) * (((w + 1 : ℝ) / (T : ℝ)) + ((T * (T - 1) : ℝ) / ((p : ℝ) ^ d)))
    let f : ℕ := 2 * Nat.ceil ((p : ℝ) / (w : ℝ)) + 5 * (2 * T - 1)
    2 ≤ T ∧ T < p ∧ 3 ≤ c ∧ ρ * (p : ℝ) < 2000 ∧
    2 * ρ * (P : ℝ) ≤ (c : ℝ) ∧ 2 * c + 2 * f ≤ P := by
  sorry

/-- **Corollary 6.5 (`jres:numeric`, asymptotic parameter verification).**
For all sufficiently large integers `p` (explicitly `p ≥ 10^12`), setting `P = p - 1`, `d = 2`,
`w = ⌈p^(1/3) / 2⌉`, `T = ⌊4 p^(2/3) / 9⌋`, `c = ⌈2 ρ P⌉`, and `u = ⌊p - 26 p^(2/3)⌋`
satisfies `1 ≤ w`, `2 ≤ T < p`, `3 ≤ c`, `2 * ρ * P ≤ c`, and `2 * c + 2 * f + u ≤ P`. -/
theorem jres_numeric_asymptotic :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p →
      let P : ℕ := p - 1
      let d : ℕ := 2
      let w : ℕ := Nat.ceil ((p : ℝ) ^ ((1 : ℝ) / 3) / 2)
      let T : ℕ := Nat.floor (4 * (p : ℝ) ^ ((2 : ℝ) / 3) / 9)
      let ρ : ℝ := (d : ℝ) * (((w + 1 : ℝ) / (T : ℝ)) + ((T * (T - 1) : ℝ) / ((p : ℝ) ^ d)))
      let f : ℕ := 2 * Nat.ceil ((p : ℝ) / (w : ℝ)) + 5 * (2 * T - 1)
      let c : ℕ := Nat.ceil (2 * ρ * (P : ℝ))
      let u : ℕ := Nat.floor ((p : ℝ) - 26 * (p : ℝ) ^ ((2 : ℝ) / 3))
      1 ≤ w ∧ 2 ≤ T ∧ T < p ∧ 3 ≤ c ∧
      2 * ρ * (P : ℝ) ≤ (c : ℝ) ∧ 2 * c + 2 * f + u ≤ P := by
  sorry

/-- **Lemma 9.4 (`radq:long`).**
Let `N` be a linear family of commuting nilpotent operators on a finite-dimensional space `T`
over an infinite field `k` of prime characteristic `p`, let `X₀ ∈ N` maximize `rank(Y^m)` over
`Y ∈ N` for all `m`, and let `2 ≤ b < p`. Then there exists a subspace `H ≤ N` with
`b * codim_N H ≤ jordanLongSize X₀ b` on which all products of `2b` members vanish. -/
theorem radq_long {k T : Type*} {p : ℕ} [Fact p.Prime]
    [Field k] [Infinite k] [CharP k p]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (N : Submodule k (Module.End k T))
    (hcomm : ∀ X ∈ N, ∀ Y ∈ N, Commute X Y)
    (hnil : ∀ X ∈ N, IsNilpotent X)
    (X₀ : Module.End k T) (hX₀ : X₀ ∈ N)
    (hgen : ∀ (m : ℕ), ∀ Y ∈ N,
      Module.finrank k (LinearMap.range (Y ^ m)) ≤
        Module.finrank k (LinearMap.range (X₀ ^ m)))
    (b : ℕ) (hb1 : 2 ≤ b) (hbp : b < p) :
    ∃ H : Submodule k (Module.End k T), H ≤ N ∧
      b * Module.finrank k (N ⧸ H.comap N.subtype) ≤ jordanLongSize X₀ b ∧
      ∀ f : Fin (2 * b) → Module.End k T, (∀ i, f i ∈ H) →
        (List.ofFn f).prod = 0 := by
  sorry

/-- **Lemma 10.1 (`simn:flag`).**
Let `N` be a linear family of commuting nilpotent operators on a space `T` of dimension
strictly below `p` over an infinite field `k` of prime characteristic `p`, and let `X₀ ∈ N`
maximize `rank(Y^m)` over `Y ∈ N` for all `m`. Then there exist subspaces `H b ≤ N` for
`2 ≤ b < p`, increasing with `b`, such that `codim_N (H b) ≤ simnFlagBound X₀ b` and all
products of `2b` members of `H b` vanish. -/
theorem simn_flag {k T : Type*} {p : ℕ} [Fact p.Prime]
    [Field k] [Infinite k] [CharP k p]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (hdim : Module.finrank k T < p)
    (N : Submodule k (Module.End k T))
    (hcomm : ∀ X ∈ N, ∀ Y ∈ N, Commute X Y)
    (hnil : ∀ X ∈ N, IsNilpotent X)
    (X₀ : Module.End k T) (hX₀ : X₀ ∈ N)
    (hgen : ∀ (m : ℕ), ∀ Y ∈ N,
      Module.finrank k (LinearMap.range (Y ^ m)) ≤
        Module.finrank k (LinearMap.range (X₀ ^ m))) :
    ∃ H : ℕ → Submodule k (Module.End k T),
      (∀ b, 2 ≤ b → b < p → H b ≤ N) ∧
      (∀ b₁ b₂, 2 ≤ b₁ → b₁ ≤ b₂ → b₂ < p → H b₁ ≤ H b₂) ∧
      (∀ b, 2 ≤ b → b < p →
        Module.finrank k (N ⧸ (H b).comap N.subtype) ≤ simnFlagBound X₀ b) ∧
      (∀ b, 2 ≤ b → b < p →
        ∀ f : Fin (2 * b) → Module.End k T, (∀ i, f i ∈ H b) →
          (List.ofFn f).prod = 0) := by
  sorry

/-- **Lemma 12.1 (`exlw:add`).**
Given a positive-dimensional finite-dimensional `k`-vector space `L`, a family of multilinear
forms `Φ u` of arity `l u` on `L`, and a nonempty finite family `I` of priced bases `F i` such
that every basis tuple of `F i` detected by `Φ u` costs at least `f i u`, there exists a single
priced basis `F'` with total price `∑ i ∈ I, (F i).totalPrice`, maximum price at most
`∑ i ∈ I, (F i).maxPrice`, and cost at least `∑ i ∈ I, f i u` for every `Φ u`-detected tuple. -/
theorem exlw_add {k L U ι : Type*} [Field k] [AddCommGroup L] [Module k L]
    [FiniteDimensional k L] (hL : 0 < Module.finrank k L)
    (l : U → ℕ)
    (Φ : ∀ u : U, MultilinearMap (RingHom.id k) (fun _ : Fin (l u) => L) k)
    (I : Finset ι) (hI : I.Nonempty)
    (F : ι → PricedBasis k L) (f : ι → U → ℝ)
    (hbound : ∀ i ∈ I, ∀ u : U, ∀ t : Fin (l u) → Fin (Module.finrank k L),
      Φ u (fun j => (F i).basis (t j)) ≠ 0 → f i u ≤ (F i).tupleCost t) :
    ∃ F' : PricedBasis k L,
      F'.totalPrice = ∑ i ∈ I, (F i).totalPrice ∧
      F'.maxPrice ≤ ∑ i ∈ I, (F i).maxPrice ∧
      ∀ u : U, ∀ v : Fin (l u) → L,
        Φ u v ≠ 0 → ∑ i ∈ I, f i u ≤ F'.vecTupleCost v := by
  sorry

/-- **Theorem 12.2 (`exlw:law`, minimax dual).**
Given a positive-dimensional finite-dimensional `k`-vector space `L`, a nonempty finite set `U`
of positive integers, nonzero multilinear forms `Φ u` (`u ∈ U`) of arity `l u` on `L`, and
`j > 0`, suppose every priced basis `F` of `L` admits some `u ∈ U` with
`F.minDetectedCost (Φ u) / u ≤ F.totalPrice / j + 4 * F.maxPrice`. Then there exists a
probability distribution `μ` on `U` satisfying
`∑ u ∈ U, μ u * (F.minDetectedCost (Φ u) / u) ≤ F.totalPrice / j + 4 * F.maxPrice`
simultaneously for all priced bases `F`. -/
theorem exlw_law_minimax {k L : Type*} [Field k] [AddCommGroup L] [Module k L]
    [FiniteDimensional k L] (hL : 0 < Module.finrank k L)
    (U : Finset ℕ) (hU : U.Nonempty) (hUpos : ∀ u ∈ U, 0 < u)
    (l : ℕ → ℕ)
    (Φ : ∀ u : ℕ, MultilinearMap (RingHom.id k) (fun _ : Fin (l u) => L) k)
    (hΦ : ∀ u ∈ U, Φ u ≠ 0)
    (j : ℝ) (hj : 0 < j)
    (hsingle : ∀ F : PricedBasis k L, ∃ u ∈ U,
      F.minDetectedCost (Φ u) / (u : ℝ) ≤ F.totalPrice / j + 4 * F.maxPrice) :
    ∃ μ : ℕ → ℝ,
      (∀ u ∈ U, 0 ≤ μ u) ∧
      (∑ u ∈ U, μ u = 1) ∧
      ∀ F : PricedBasis k L,
        ∑ u ∈ U, μ u * (F.minDetectedCost (Φ u) / (u : ℝ)) ≤
          F.totalPrice / j + 4 * F.maxPrice := by
  sorry

/-- **Theorem 12.3 (`exlw:measure`, inverse-moment bound).**
Let `μ` be a probability measure supported on `(0, 1]` and `c, z > 0` with `c * z^2 ≥ 1`.
Suppose `∫⁻ t, ofReal (posPart (1 - β / t)) ∂μ ≤ ofReal (c * z^2 * (1 - β)^2)` for all
`β ∈ [-1, 1)`. Then `t ↦ t⁻¹` is `μ`-integrable and
`(1 / z) * ∫ t, t⁻¹ ∂μ ≤ 2 * c * z + 2 * √(c * (c * z^2 - 1))`. -/
theorem exlw_measure_inv_moment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Ioc (0 : ℝ) 1)ᶜ = 0)
    (c z : ℝ) (hc : 0 < c) (hz : 0 < z) (hcz : 1 ≤ c * z ^ 2)
    (hineq : ∀ β ∈ Set.Ico (-1 : ℝ) 1,
      ∫⁻ t, ENNReal.ofReal (posPart (1 - β / t)) ∂μ ≤
        ENNReal.ofReal (c * z ^ 2 * (1 - β) ^ 2)) :
    Integrable (fun t : ℝ => t⁻¹) μ ∧
    (1 / z) * ∫ t, t⁻¹ ∂μ ≤ 2 * c * z + 2 * Real.sqrt (c * (c * z ^ 2 - 1)) := by
  sorry

/-- **Theorem 12.5 (`exlw:convex`).**
Let `μ` be a probability measure supported on `(0, 1]`, and let `w_inf ≥ 0` and `w : ℕ+ → ℝ`
be nonnegative weights with `Summable w` and `w_inf + ∑' k, w k = 1` such that for all
`β ∈ [-1, 1)`, `∫⁻ t, ofReal (posPart (1 - β / t)) ∂μ ≤ ofReal (w_inf * (1 - β)^2 + ∑' k, w k * Ibeta β (2k))`.
Then `t ↦ t⁻¹` is `μ`-integrable with `∫ t, t⁻¹ ∂μ = 2`, the tilted measure
`tiltedMeasure μ` is a probability measure of mean `1/2` dominated by `nuMeasure w_inf w`
in convex order, `1/2 ≤ ∫ t, t ∂μ ≤ 2/3 - (1/6) * ∑' k, w k / k^2`, and if `w 1 = 1`
then `μ = Measure.dirac (1 / 2)`. -/
theorem exlw_convex (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Ioc (0 : ℝ) 1)ᶜ = 0)
    (w_inf : ℝ) (w : ℕ+ → ℝ)
    (hw_inf : 0 ≤ w_inf) (hw : ∀ k, 0 ≤ w k)
    (hw_sum : Summable w) (hw_tot : w_inf + ∑' k : ℕ+, w k = 1)
    (hineq : ∀ β ∈ Set.Ico (-1 : ℝ) 1,
      ∫⁻ t, ENNReal.ofReal (posPart (1 - β / t)) ∂μ ≤
        ENNReal.ofReal (w_inf * (1 - β) ^ 2 + ∑' k : ℕ+, w k * Ibeta β (2 * (k : ℝ)))) :
    Integrable (fun t : ℝ => t⁻¹) μ ∧
    (∫ t, t⁻¹ ∂μ = 2) ∧
    IsProbabilityMeasure (tiltedMeasure μ) ∧
    (∫ t, t ∂(tiltedMeasure μ) = 1 / 2) ∧
    (∀ φ : ℝ → ℝ, ContinuousOn φ (Set.Icc (0 : ℝ) 1) →
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ →
      ∫ t, φ t ∂(tiltedMeasure μ) ≤ ∫ t, φ t ∂(nuMeasure w_inf w)) ∧
    (1 / 2 ≤ ∫ t, t ∂μ) ∧
    (∫ t, t ∂μ ≤ 2 / 3 - (1 / 6) * ∑' k : ℕ+, w k / (k : ℝ) ^ 2) ∧
    (w 1 = 1 → μ = Measure.dirac (1 / 2)) := by
  sorry

/-- **Corollary 12.6 (`exlw:gain`, analytic gain bound).**
Under the endpoint hypotheses of Theorem 12.5 on `μ`, `w_inf`, and `w`, suppose `C : ℝ`
satisfies `(tiltedMeasure μ (Set.Ioc r 1)).toReal ≤ min 1 (C * (1 - r))` for all `r ∈ (0, 1)`.
Then for every `β ∈ (0, 1)`,
`gain β := 4 / (√(β^2 - Sbeta w β) + √((2 - β)^2 - Sbeta w β))^2`
satisfies `gain β ≤ C` and `gain β ≤ 2`; moreover, if `w k > 0` for some `k : ℕ+`, then
`1 < gain β` for some `β ∈ (0, 1)`, and if `w 1 = 1`, then `gain (1 / 2) = 2`. -/
theorem exlw_gain (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Ioc (0 : ℝ) 1)ᶜ = 0)
    (w_inf : ℝ) (w : ℕ+ → ℝ)
    (hw_inf : 0 ≤ w_inf) (hw : ∀ k, 0 ≤ w k)
    (hw_sum : Summable w) (hw_tot : w_inf + ∑' k : ℕ+, w k = 1)
    (hineq : ∀ β ∈ Set.Ico (-1 : ℝ) 1,
      ∫⁻ t, ENNReal.ofReal (posPart (1 - β / t)) ∂μ ≤
        ENNReal.ofReal (w_inf * (1 - β) ^ 2 + ∑' k : ℕ+, w k * Ibeta β (2 * (k : ℝ))))
    (C : ℝ)
    (hchord : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (tiltedMeasure μ (Set.Ioc r 1)).toReal ≤ min 1 (C * (1 - r))) :
    let gain (β : ℝ) : ℝ :=
      4 / (Real.sqrt (β ^ 2 - Sbeta w β) + Real.sqrt ((2 - β) ^ 2 - Sbeta w β)) ^ 2
    (∀ β ∈ Set.Ioo (0 : ℝ) 1, gain β ≤ C) ∧
    (∀ β ∈ Set.Ioo (0 : ℝ) 1, gain β ≤ 2) ∧
    ((∃ k : ℕ+, 0 < w k) → ∃ β ∈ Set.Ioo (0 : ℝ) 1, 1 < gain β) ∧
    (w 1 = 1 → gain (1 / 2) = 2) := by
  sorry

end CarlssonExcess
