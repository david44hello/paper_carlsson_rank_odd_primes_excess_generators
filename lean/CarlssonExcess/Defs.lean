-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section

namespace CarlssonExcess

open Module MeasureTheory

/-! ## Elementary abelian p-group algebra and augmentation ideals -/

/-- The elementary abelian p-group `E = (ℤ/p)^h` as an additive `ZMod p`-vector space. -/
abbrev ElemAb (p h : ℕ) := Fin h → ZMod p

/-- The group algebra `k[E]` of `E = (ℤ/p)^h` over a commutative ring `k`. -/
abbrev GroupAlg (k : Type*) [CommRing k] (p h : ℕ) := AddMonoidAlgebra k (ElemAb p h)

/-- The augmentation algebra homomorphism `k[E] →ₐ[k] k` sending every group element to `1`. -/
def augHom (k : Type*) [CommRing k] (p h : ℕ) : GroupAlg k p h →ₐ[k] k :=
  AddMonoidAlgebra.lift k k (ElemAb p h) (1 : Multiplicative (ElemAb p h) →* k)

/-- The augmentation ideal `J = ker(ε : k[E] → k)`. -/
def augIdeal (k : Type*) [CommRing k] (p h : ℕ) : Ideal (GroupAlg k p h) :=
  RingHom.ker (augHom k p h).toRingHom

/-- The group difference element `[g] - 1` in `k[E]`. -/
def augDiff (k : Type*) [CommRing k] (p h : ℕ) (g : ElemAb p h) : GroupAlg k p h :=
  AddMonoidAlgebra.single g (1 : k) - 1

/-- The augmentation ideal `J_H` of a subgroup `H ≤ E` inside `k[E]`. -/
def subgroupAugIdeal (k : Type*) [CommRing k] (p h : ℕ)
    (H : Submodule (ZMod p) (ElemAb p h)) : Ideal (GroupAlg k p h) :=
  Ideal.span {x : GroupAlg k p h | ∃ g ∈ H, x = augDiff k p h g}

/-- The `u`-th radical power `J^u Y` of a `k[E]`-module `Y`. -/
def radPow (k : Type*) [CommRing k] (p h : ℕ)
    (Y : Type*) [AddCommGroup Y] [Module (GroupAlg k p h) Y] (u : ℕ) :
    Submodule (GroupAlg k p h) Y :=
  (augIdeal k p h ^ u) • (⊤ : Submodule (GroupAlg k p h) Y)

/-- The shifted radical quotient `Y[u] = J^u Y / J^(u+w) Y` of width `w`. -/
abbrev ShiftQuot (p h : ℕ) (Y : Type*) [AddCommGroup Y]
    [Module (GroupAlg (ZMod p) p h) Y] (u w : ℕ) :=
  radPow (ZMod p) p h Y u ⧸
    (radPow (ZMod p) p h Y (u + w)).comap (radPow (ZMod p) p h Y u).subtype

lemma augDiff_mem_augIdeal (k : Type*) [CommRing k] (p h : ℕ) (g : ElemAb p h) :
    augDiff k p h g ∈ augIdeal k p h := by
  change augHom k p h (AddMonoidAlgebra.single g (1 : k) - 1) = 0
  rw [map_sub, map_one, augHom, AddMonoidAlgebra.lift_single]
  simp

lemma smul_radPow_le {p h : ℕ} {Y : Type*} [AddCommGroup Y]
    [Module (GroupAlg (ZMod p) p h) Y] (u : ℕ) (g : ElemAb p h)
    {y : Y} (hy : y ∈ radPow (ZMod p) p h Y u) :
    (augDiff (ZMod p) p h g) • y ∈ radPow (ZMod p) p h Y (u + 1) := by
  rw [radPow, pow_succ', Submodule.mul_smul]
  exact Submodule.smul_mem_smul (augDiff_mem_augIdeal (ZMod p) p h g) hy

/-- Multiplication by `[g] - 1` as a shifted map `Y[u] →ₗ[ZMod p] Y[u+1]`. -/
def shiftDiff {p h : ℕ} (Y : Type*) [AddCommGroup Y] [Module (ZMod p) Y]
    [Module (GroupAlg (ZMod p) p h) Y]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) Y]
    (u w : ℕ) (g : ElemAb p h) :
    ShiftQuot p h Y u w →ₗ[ZMod p] ShiftQuot p h Y (u + 1) w :=
  Submodule.mapQ
    ((radPow (ZMod p) p h Y (u + w)).comap (radPow (ZMod p) p h Y u).subtype
      |>.restrictScalars (ZMod p))
    ((radPow (ZMod p) p h Y (u + 1 + w)).comap (radPow (ZMod p) p h Y (u + 1)).subtype
      |>.restrictScalars (ZMod p))
    { toFun := fun y => ⟨(augDiff (ZMod p) p h g) • y.1, smul_radPow_le u g y.2⟩
      map_add' := fun x y => Subtype.ext (smul_add _ x.1 y.1)
      map_smul' := fun c x => by
        apply Subtype.ext
        simp only [RingHom.id_apply, Submodule.coe_smul_of_tower]
        rw [← algebraMap_smul (GroupAlg (ZMod p) p h) c x.1,
            ← algebraMap_smul (GroupAlg (ZMod p) p h) c,
            smul_smul, smul_smul, mul_comm] }
    (by
      intro y hy
      simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.coe_subtype,
        LinearMap.coe_mk, AddHom.coe_mk] at hy ⊢
      have h1 := smul_radPow_le (u + w) g hy
      rwa [show u + w + 1 = u + 1 + w by omega] at h1)

/-- Multiplication by a group element `g ∈ E` on a `ZMod p[E]`-module as a `ZMod p`-linear map. -/
def groupElemLin {p h : ℕ} (B : Type*) [AddCommGroup B] [Module (ZMod p) B]
    [Module (GroupAlg (ZMod p) p h) B]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) B] (g : ElemAb p h) :
    B →ₗ[ZMod p] B where
  toFun b := (AddMonoidAlgebra.single g (1 : ZMod p)) • b
  map_add' x y := smul_add _ x y
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [← algebraMap_smul (GroupAlg (ZMod p) p h) c x,
        ← algebraMap_smul (GroupAlg (ZMod p) p h) c,
        smul_smul, smul_smul, mul_comm]

/-- Group homomorphism `E →* End_K(K ⊗ B)` induced by a `ZMod p[E]`-module `B`. -/
def groupElemExtHom {p h : ℕ} (K : Type*) [CommRing K] [Algebra (ZMod p) K]
    (B : Type*) [AddCommGroup B] [Module (ZMod p) B]
    [Module (GroupAlg (ZMod p) p h) B]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) B] :
    Multiplicative (ElemAb p h) →* Module.End K (TensorProduct (ZMod p) K B) where
  toFun g := LinearMap.baseChange K (groupElemLin B (Multiplicative.toAdd g))
  map_one' := by
    apply LinearMap.restrictScalars_injective (ZMod p)
    apply TensorProduct.ext'
    intro c b
    change LinearMap.baseChange K (groupElemLin B (0 : ElemAb p h)) (c ⊗ₜ[ZMod p] b) =
      c ⊗ₜ[ZMod p] b
    rw [LinearMap.baseChange_tmul]
    simp only [groupElemLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← AddMonoidAlgebra.one_def, one_smul]
  map_mul' g₁ g₂ := by
    apply LinearMap.restrictScalars_injective (ZMod p)
    apply TensorProduct.ext'
    intro c b
    change LinearMap.baseChange K (groupElemLin B (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂)) (c ⊗ₜ[ZMod p] b) =
      LinearMap.baseChange K (groupElemLin B (Multiplicative.toAdd g₁))
        (LinearMap.baseChange K (groupElemLin B (Multiplicative.toAdd g₂)) (c ⊗ₜ[ZMod p] b))
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    congr 1
    simp only [groupElemLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [smul_smul, AddMonoidAlgebra.single_mul_single, one_mul]

/-- Algebra homomorphism `K[E] →ₐ[K] End_K(K ⊗[ZMod p] B)` extending the action of `ZMod p[E]`. -/
def actExt {p h : ℕ} (K : Type*) [CommRing K] [Algebra (ZMod p) K]
    (B : Type*) [AddCommGroup B] [Module (ZMod p) B]
    [Module (GroupAlg (ZMod p) p h) B]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) B] :
    GroupAlg K p h →ₐ[K] Module.End K (TensorProduct (ZMod p) K B) :=
  AddMonoidAlgebra.lift K (Module.End K (TensorProduct (ZMod p) K B)) (ElemAb p h)
    (groupElemExtHom K B)

/-- The rank of `x^l` acting on `K ⊗[ZMod p] B` for a field extension `K / ZMod p`. -/
def rankPow {p h : ℕ} (K : Type*) [Field K] [Algebra (ZMod p) K]
    (B : Type*) [AddCommGroup B] [Module (ZMod p) B]
    [Module (GroupAlg (ZMod p) p h) B]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) B]
    (x : GroupAlg K p h) (l : ℕ) : ℕ :=
  Module.finrank K (LinearMap.range ((actExt K B x) ^ l))

/-- The generic rank `r_l` of `x^l` on `B` for `x ∈ J` over the algebraic closure of `ZMod p`. -/
def genericRankPow (p h : ℕ) [Fact p.Prime]
    (B : Type*) [AddCommGroup B] [Module (ZMod p) B]
    [Module (GroupAlg (ZMod p) p h) B]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) B] (l : ℕ) : ℕ :=
  sSup {r : ℕ | ∃ x ∈ augIdeal (AlgebraicClosure (ZMod p)) p h,
    rankPow (AlgebraicClosure (ZMod p)) B x l = r}

/-- `B_i = ker(x^i)` on `K ⊗[ZMod p] B`. -/
def kerPowExt {p h : ℕ} (K : Type*) [Field K] [Algebra (ZMod p) K]
    (B : Type*) [AddCommGroup B] [Module (ZMod p) B]
    [Module (GroupAlg (ZMod p) p h) B]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) B]
    (x : GroupAlg K p h) (i : ℕ) : Submodule K (TensorProduct (ZMod p) K B) :=
  LinearMap.ker ((actExt K B x) ^ i)

/-- The Jordan multiplicity space `C_l = B_l / (B_{l-1} + x B_{l+1})` as a `K`-vector space. -/
abbrev MultSpaceExt {p h : ℕ} (K : Type*) [Field K] [Algebra (ZMod p) K]
    (B : Type*) [AddCommGroup B] [Module (ZMod p) B]
    [Module (GroupAlg (ZMod p) p h) B]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) B]
    (x : GroupAlg K p h) (l : ℕ) :=
  letI : AddCommGroup (TensorProduct (ZMod p) K B) := inferInstance
  letI : HasQuotient (↥(kerPowExt K B x l)) (Submodule K (↥(kerPowExt K B x l))) :=
    Submodule.hasQuotient
  (↥(kerPowExt K B x l)) ⧸
    ((kerPowExt K B x (l - 1) ⊔
      (kerPowExt K B x (l + 1)).map (actExt K B x)).comap
      (kerPowExt K B x l).subtype)

/-- Induced action of `y ∈ K[E]` on `C_l = B_l / (B_{l-1} + x B_{l+1})`. -/
def actMultSpace {p h : ℕ} (K : Type*) [Field K] [Algebra (ZMod p) K]
    (B : Type*) [AddCommGroup B] [Module (ZMod p) B]
    [Module (GroupAlg (ZMod p) p h) B]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) B]
    (x y : GroupAlg K p h) (l : ℕ) :
    Module.End K (MultSpaceExt K B x l) :=
  Submodule.mapQ _ _
    ((actExt K B y).restrict (p := kerPowExt K B x l) (q := kerPowExt K B x l) (by
      intro v hv
      simp only [kerPowExt, LinearMap.mem_ker] at hv ⊢
      have hcomm : (actExt K B x) ^ l * actExt K B y = actExt K B y * (actExt K B x) ^ l := by
        rw [← map_pow, ← map_mul, ← map_mul, mul_comm]
      have h1 := LinearMap.congr_fun hcomm v
      simp only [mul_apply_eq_comp] at h1
      rw [h1, hv, map_zero]))
    (by
      intro v hv
      simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.restrict_apply,
        Submodule.mem_sup] at hv ⊢
      rcases hv with ⟨u, hu, w, hw, hsum⟩
      refine ⟨actExt K B y u, ?_, actExt K B y w, ?_, by rw [← map_add, hsum]⟩
      · simp only [kerPowExt, LinearMap.mem_ker] at hu ⊢
        have hcomm : (actExt K B x) ^ (l - 1) * actExt K B y =
            actExt K B y * (actExt K B x) ^ (l - 1) := by
          rw [← map_pow, ← map_mul, ← map_mul, mul_comm]
        have h1 := LinearMap.congr_fun hcomm u
        simp only [mul_apply_eq_comp] at h1
        rw [h1, hu, map_zero]
      · rcases hw with ⟨z, hz, rfl⟩
        refine ⟨actExt K B y z, ?_, ?_⟩
        · simp only [SetLike.mem_coe, kerPowExt, LinearMap.mem_ker] at hz ⊢
          have hcomm : (actExt K B x) ^ (l + 1) * actExt K B y =
              actExt K B y * (actExt K B x) ^ (l + 1) := by
            rw [← map_pow, ← map_mul, ← map_mul, mul_comm]
          have h1 := LinearMap.congr_fun hcomm z
          simp only [mul_apply_eq_comp] at h1
          rw [h1, hz, map_zero]
        · have hcomm : actExt K B x * actExt K B y = actExt K B y * actExt K B x := by
            rw [← map_mul, ← map_mul, mul_comm]
          exact LinearMap.congr_fun hcomm z)

/-! ## Commuting nilpotent operators and Jordan block statistics -/

/-- Number of Jordan blocks of length at least `m` for a nilpotent endomorphism `X`:
`dim(im(X^(m-1)) ∩ ker(X))` for `m ≥ 1`, and `0` for `m = 0`. -/
def jordanBlockCountGe {k T : Type*} [Field k] [AddCommGroup T] [Module k T]
    (X : Module.End k T) (m : ℕ) : ℕ :=
  if m = 0 then 0
  else Module.finrank k (↥(LinearMap.range (X ^ (m - 1)) ⊓ LinearMap.ker X))

/-- Number of Jordan blocks of exact length `l` for a nilpotent endomorphism `X`. -/
def jordanBlockCountEq {k T : Type*} [Field k] [AddCommGroup T] [Module k T]
    (X : Module.End k T) (l : ℕ) : ℕ :=
  jordanBlockCountGe X l - jordanBlockCountGe X (l + 1)

/-- Total size of all Jordan blocks of `X` of length at least `b`. -/
def jordanLongSize {k T : Type*} [Field k] [AddCommGroup T] [Module k T]
    [FiniteDimensional k T] (X : Module.End k T) (b : ℕ) : ℕ :=
  ∑ l ∈ Finset.Icc b (Module.finrank k T), l * jordanBlockCountEq X l

/-- The flag codimension weight `f_b(l) = ⌊(l + b - 1) / (2b - 1)⌋` for `l ≥ b` and `0` for `l < b`. -/
def simnWeight (b l : ℕ) : ℕ :=
  if l < b then 0 else (l + b - 1) / (2 * b - 1)

/-- Total flag codimension bound `∑_j f_b(l_j)` for a nilpotent endomorphism `X`. -/
def simnFlagBound {k T : Type*} [Field k] [AddCommGroup T] [Module k T]
    [FiniteDimensional k T] (X : Module.End k T) (b : ℕ) : ℕ :=
  ∑ l ∈ Finset.Icc 1 (Module.finrank k T), jordanBlockCountEq X l * simnWeight b l

/-! ## Priced bases and multilinear form detection (Section 12.1-12.2) -/

/-- A basis of a finite-dimensional vector space `L` equipped with nonnegative real prices. -/
structure PricedBasis (k L : Type*) [Field k] [AddCommGroup L] [Module k L]
    [FiniteDimensional k L] where
  basis : Module.Basis (Fin (Module.finrank k L)) k L
  price : Fin (Module.finrank k L) → ℝ
  price_nonneg : ∀ i, 0 ≤ price i

/-- Total price `C_F = ∑_i price(e_i)` of a priced basis. -/
def PricedBasis.totalPrice {k L : Type*} [Field k] [AddCommGroup L] [Module k L]
    [FiniteDimensional k L] (F : PricedBasis k L) : ℝ :=
  ∑ i, F.price i

/-- Maximum price `γ_F = max_i price(e_i)` of a priced basis (0 if `L = 0`). -/
def PricedBasis.maxPrice {k L : Type*} [Field k] [AddCommGroup L] [Module k L]
    [FiniteDimensional k L] (F : PricedBasis k L) : ℝ :=
  Finset.univ.fold max 0 F.price

/-- Price of a vector `v ∈ L` relative to a priced basis `F`: maximum price of any basis vector
occurring with nonzero coefficient in `v` (0 if `v = 0`). -/
def PricedBasis.vecPrice {k L : Type*} [Field k] [AddCommGroup L] [Module k L]
    [FiniteDimensional k L] (F : PricedBasis k L) (v : L) : ℝ :=
  letI := Classical.decEq k
  (Finset.univ.filter fun i => F.basis.repr v i ≠ 0).fold max 0 F.price

/-- Cost of a tuple of basis indices relative to `F`. -/
def PricedBasis.tupleCost {k L : Type*} [Field k] [AddCommGroup L] [Module k L]
    [FiniteDimensional k L] {l : ℕ} (F : PricedBasis k L)
    (t : Fin l → Fin (Module.finrank k L)) : ℝ :=
  ∑ j, F.price (t j)

/-- Cost of an arbitrary tuple of vectors in `L` relative to `F`. -/
def PricedBasis.vecTupleCost {k L : Type*} [Field k] [AddCommGroup L] [Module k L]
    [FiniteDimensional k L] {l : ℕ} (F : PricedBasis k L) (v : Fin l → L) : ℝ :=
  ∑ j, F.vecPrice (v j)

/-- Minimum cost `m_F(Φ)` of a basis tuple detected by a multilinear form `Φ`
(0 if `Φ` vanishes on all basis tuples). -/
def PricedBasis.minDetectedCost {k L : Type*} [Field k] [AddCommGroup L] [Module k L]
    [FiniteDimensional k L] {l : ℕ} (F : PricedBasis k L)
    (Φ : MultilinearMap (RingHom.id k) (fun _ : Fin l => L) k) : ℝ :=
  sInf {c : ℝ | ∃ t : Fin l → Fin (Module.finrank k L),
    Φ (fun j => F.basis (t j)) ≠ 0 ∧ F.tupleCost t = c}

/-! ## Universal excess probability measures and convex order (Section 12.3-12.5) -/

/-- Distance `‖x‖` from a real number `x` to the nearest integer. -/
def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- The floor integral `∫_0^r ⌊(1 + w)/2⌋ dw`. -/
def floorIntegral (r : ℝ) : ℝ :=
  ∫ w in (0 : ℝ)..r, (Int.floor ((1 + w) / 2) : ℝ)

/-- The kernel function `I_β(y) = (4 / y^2) ∫_0^{y(1-β)} ⌊(1+w)/2⌋ dw` for `y > 0`. -/
def Ibeta (β y : ℝ) : ℝ :=
  if y ≤ 0 then 0 else (4 / y ^ 2) * floorIntegral (y * (1 - β))

/-- The midpoint-grid uniform probability measure `ν_k` on `{(2i-1)/(2k) : 1 ≤ i ≤ k}` for `k ≥ 1`,
and the uniform Lebesgue measure `ν_∞` on `[0, 1]` for `k = 0`. -/
def midpointNu (k : ℕ) : Measure ℝ :=
  if k = 0 then volume.restrict (Set.Icc (0 : ℝ) 1)
  else ((k : ENNReal)⁻¹) • ∑ i : Fin k,
    Measure.dirac ((2 * (i.val : ℝ) + 1) / (2 * (k : ℝ)))

/-- The mixture probability measure `ν = w_∞ ν_∞ + ∑_{k ≥ 1} w_k ν_k`. -/
def nuMeasure (w_inf : ℝ) (w : ℕ+ → ℝ) : Measure ℝ :=
  ENNReal.ofReal w_inf • midpointNu 0 +
  Measure.sum (fun k : ℕ+ => ENNReal.ofReal (w k) • midpointNu k.val)

/-- The tilted measure `dμ̂ = (2t)⁻¹ dμ` on `(0, 1]`. -/
def tiltedMeasure (μ : Measure ℝ) : Measure ℝ :=
  μ.withDensity (fun t => ENNReal.ofReal (1 / (2 * t)))

/-- The grid-defect sum `S(β) = ∑_{k ≥ 1} w_k ‖k β‖^2 / k^2`. -/
def Sbeta (w : ℕ+ → ℝ) (β : ℝ) : ℝ :=
  ∑' k : ℕ+, w k * (distToInt ((k : ℝ) * β)) ^ 2 / (k : ℝ) ^ 2

/-- Positive part `r_+ = max(r, 0)`. -/
def posPart (r : ℝ) : ℝ := max r 0

end CarlssonExcess
