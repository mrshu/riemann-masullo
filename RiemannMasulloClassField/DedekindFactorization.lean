module

public import RiemannMasullo.Ch14_ZerosHecke.DedekindFactorization
public import RiemannMasulloClassField.Remark8131
import Mathlib.Analysis.Complex.Circle
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.IdealMap
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.IntegralDomain

import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.NormTopology.FiniteNormArithmetic
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.OnePlaceBaseNorm
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Ramification.Splitting.FinitePlaceIdeal
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.SUnit.Herbrand
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.OnePlaceNormKernel
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.LocalGlobalArtinCompatibility.Factorization
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.Core

/-!
# Cyclic Artin factorization from class field theory

The norm kernel supplies the character group of the cyclic class field.
At each finite place, the local order of norms determines the residue
degree and the number of unramified character powers.
-/

public noncomputable section

open scoped NumberField
open Monoid GlobalClassFieldTheory.Reciprocity GlobalClassFieldTheory.GlobalClassFields

/-- Abstract local character computation from the norm valuation lattice.
The kernel of the order map is the valuation-ring units. -/
private theorem finiteCharacter_localOrder_data {G : Type*} [CommGroup G]
    (ψ : G →* Circle) [Finite ψ.range] (ord : G →* Multiplicative ℤ) (π : G)
    (hπ : ord π = Multiplicative.ofAdd 1) {e f : ℕ} (hf : 0 < f)
    (hDegree : Nat.card ψ.range = e * f)
    (hNormDiv : ∀ x ∈ ψ.ker, (f : ℤ) ∣ (ord x).toAdd)
    (hNormLift : ∃ t ∈ ψ.ker, ord t = Multiplicative.ofAdd (f : ℤ)) :
    (∀ j : ℕ, (∀ x, ord x = 1 → ψ x ^ j = 1) ↔ e ∣ j) ∧
      orderOf (ψ π ^ e) = f := by
  let ordMod : G →* Multiplicative (ZMod f) :=
    (Int.castAddHom (ZMod f)).toMultiplicative.comp ord
  have hMod (x : G) : ordMod x = 1 ↔ (f : ℤ) ∣ (ord x).toAdd := by
    change ((ord x).toAdd : ZMod f) = 0 ↔ _
    exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  have hker : ψ.rangeRestrict.ker ≤ ordMod.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    intro x hx
    exact (hMod x).2 (hNormDiv x hx)
  let lift := ψ.rangeRestrict.liftOfSurjective ψ.rangeRestrict_surjective ⟨ordMod, hker⟩
  have hlift (x : G) : lift (ψ.rangeRestrict x) = ordMod x :=
    ψ.rangeRestrict.liftOfRightInverse_comp_apply
      (Function.surjInv ψ.rangeRestrict_surjective)
      (Function.rightInverse_surjInv ψ.rangeRestrict_surjective) ⟨ordMod, hker⟩ x
  have hsurj : Function.Surjective lift := by
    intro z
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective z.toAdd
    use ψ.rangeRestrict (π ^ n)
    rw [hlift]
    change ((ord (π ^ n)).toAdd : ZMod f) = z.toAdd
    simpa [map_zpow, hπ] using hn
  let I := lift.ker
  have hIndex : I.index = f := by
    change lift.ker.index = f
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top]
    exact Nat.card_zmod f
  have hCard : Nat.card I = e := by
    apply Nat.eq_of_mul_eq_mul_right hf
    calc
      Nat.card I * f = Nat.card ψ.range := by rw [← hIndex, Subgroup.card_mul_index]
      _ = e * f := hDegree
  obtain ⟨t, ht, htord⟩ := hNormLift
  have hUnits (z : ψ.range) : z ∈ I ↔ ∃ x, ord x = 1 ∧ ψ.rangeRestrict x = z := by
    constructor
    · intro hz
      obtain ⟨x, rfl⟩ := ψ.rangeRestrict_surjective z
      have hz' : ordMod x = 1 := (hlift x).symm.trans hz
      obtain ⟨n, hn⟩ := (hMod x).1 hz'
      refine ⟨x / t ^ n, ?_, ?_⟩
      · rw [map_div, map_zpow, htord]
        apply Multiplicative.toAdd.injective
        change (ord x).toAdd - n * (f : ℤ) = 0
        rw [hn, mul_comm, sub_self]
      · rw [map_div, map_zpow,
          show ψ.rangeRestrict t = 1 from Subtype.ext ht, one_zpow, div_one]
    · rintro ⟨x, hx, rfl⟩
      change lift (ψ.rangeRestrict x) = 1
      rw [hlift]
      exact (hMod x).2 (by simp [hx])
  have : IsCyclic ψ.range := isCyclic_of_injective_ringHom
    (Circle.coeHom.comp ψ.range.subtype) (Subtype.coe_injective.comp Subtype.coe_injective)
  constructor
  · intro j
    rw [← hCard, ← IsCyclic.exponent_eq_card, exponent_dvd_iff_forall_pow_eq_one]
    constructor
    · intro h z
      obtain ⟨x, hx, hxz⟩ := (hUnits z.1).1 z.2
      apply Subtype.ext
      change z.1 ^ j = 1
      rw [← hxz]
      exact Subtype.ext (h x hx)
    · intro h x hx
      let z : I := ⟨ψ.rangeRestrict x, (hUnits _).2 ⟨x, hx, rfl⟩⟩
      exact congrArg (fun y : I ↦ (y.1 : Circle)) (h z)
  · let power : ψ.range →* ψ.range := powMonoidHom e
    have hPowerKer : power.ker = I := by
      apply IsCyclic.subgroup_eq_iff_card_eq.mpr
      change Nat.card (powMonoidHom e : ψ.range →* ψ.range).ker = Nat.card I
      rw [IsCyclic.card_powMonoidHom_ker, hCard, hDegree]
      exact Nat.gcd_eq_right (dvd_mul_right e f)
    have hPow (j : ℕ) : (ψ π ^ e) ^ j = 1 ↔ f ∣ j := calc
      _ ↔ (ψ.rangeRestrict π) ^ j ∈ power.ker := by
        change _ ↔ ((ψ.rangeRestrict π) ^ j) ^ e = 1
        rw [← pow_mul, Nat.mul_comm e j, pow_mul]
        have hEval : (ψ.rangeRestrict π : Circle) = ψ π := rfl
        constructor
        · intro h
          apply Subtype.ext
          simpa only [Subgroup.coe_pow, Subgroup.coe_one, hEval] using h
        · intro h
          simpa only [Subgroup.coe_pow, Subgroup.coe_one, hEval] using
            congrArg (fun y : ψ.range ↦ (y : Circle)) h
      _ ↔ ordMod (π ^ j) = 1 := by
        rw [hPowerKer, ← map_pow]
        change lift (ψ.rangeRestrict (π ^ j)) = 1 ↔ _
        rw [hlift]
      _ ↔ _ := by
        rw [hMod, map_pow, hπ, Int.toAdd_pow]
        change (f : ℤ) ∣ 1 * (j : ℤ) ↔ f ∣ j
        rw [one_mul, Int.natCast_dvd_natCast]
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one, hPow]
    · exact (hPow _).1 (pow_orderOf_eq_one _)

open IsDedekindDomain NumberField

namespace RiemannMasullo

variable {F : Type*} [Field F] [NumberField F]

local notation "U𝔽" => PontryaginDual (NumberField.IdeleClassGroup (𝓞 F) F)

private noncomputable def finiteLocalCharacter (χ : U𝔽) (v : HeightOneSpectrum (𝓞 F)) :
    (v.adicCompletion F)ˣ →* Circle :=
  χ.toMonoidHom.comp (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v)

private theorem localNormTwist_restrict_pow (χ : U𝔽) (v : HeightOneSpectrum (𝓞 F))
    (j : ℕ) (x : (v.adicCompletion F)ˣ) :
    (ideleClassNormTwist (χ ^ j) 0).restrict v (x : v.adicCompletion F) =
      (finiteLocalCharacter χ v x : ℂ) ^ j := by
  rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
  let c := IdeleClassGroup.ofAdicCompletion (𝓞 F) F v x
  change ((χ ^ j) c : ℂ) * _ ^ (0 : ℂ) = (χ c : ℂ) ^ j
  simp only [Complex.cpow_zero, mul_one]
  rw [show (χ ^ j) c = χ c ^ j from ContinuousMonoidHom.pow_apply χ j c, Circle.coe_pow]

private theorem cyclicLocalData_of_valuation (χ : U𝔽) (v : HeightOneSpectrum (𝓞 F))
    [Finite (finiteLocalCharacter χ v).range] {e f : ℕ} (hf : 0 < f)
    (hDegree : Nat.card (finiteLocalCharacter χ v).range = e * f)
    (hNormDiv : ∀ x ∈ (finiteLocalCharacter χ v).ker,
      (f : ℤ) ∣ (FiniteIdeleGroup.localOrder v x).toAdd)
    (hNormLift : ∃ t ∈ (finiteLocalCharacter χ v).ker,
      FiniteIdeleGroup.localOrder v t = Multiplicative.ofAdd (f : ℤ)) :
    (∀ j : ℕ, (ideleClassNormTwist (χ ^ j) 0).IsUnramifiedAt v ↔ e ∣ j) ∧
      IsPrimitiveRoot ((ideleClassNormTwist (χ ^ e) 0).localValue v) f := by
  let val : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
  let π := val.exists_isUniformizer_of_isCyclic_of_nontrivial.choose
  have hπ := val.exists_isUniformizer_of_isCyclic_of_nontrivial.choose_spec
  let u := Units.mk0 (π : v.adicCompletion F) hπ.ne_zero
  have hOrder : FiniteIdeleGroup.localOrder v u = Multiplicative.ofAdd 1 := by
    apply Multiplicative.toAdd.injective
    rw [FiniteIdeleGroup.localOrder_apply]
    change -WithZero.log (val π) = 1
    rw [hπ.val, Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (HeightOneSpectrum.valuedAdicCompletion_surjective F v)]
    simp
  obtain ⟨hUnram, hValue⟩ := finiteCharacter_localOrder_data (finiteLocalCharacter χ v)
    (FiniteIdeleGroup.localOrder v) u hOrder hf hDegree hNormDiv hNormLift
  have hUnram' (j : ℕ) : (ideleClassNormTwist (χ ^ j) 0).IsUnramifiedAt v ↔ e ∣ j := by
    rw [HeckeCharacter.isUnramifiedAt_iff, ← hUnram j]
    constructor
    · intro h x hx
      let xUnit : (v.adicCompletionIntegers F).units :=
        ⟨x, (FiniteIdeleGroup.localOrder_eq_zero_iff v x).1
          (congrArg Multiplicative.toAdd hx)⟩
      have hTest := h ((v.adicCompletionIntegers F).unitsEquivUnitsType xUnit)
      change (ideleClassNormTwist (χ ^ j) 0).restrict v (x : v.adicCompletion F) = 1 at hTest
      rw [localNormTwist_restrict_pow] at hTest
      apply Circle.ext
      simpa only [Circle.coe_pow, Circle.coe_one] using hTest
    · intro h x
      let xUnit := (v.adicCompletionIntegers F).unitsEquivUnitsType.symm x
      have hx := (FiniteIdeleGroup.localOrder_eq_zero_iff v xUnit.val).2 xUnit.property
      change (ideleClassNormTwist (χ ^ j) 0).restrict v (xUnit.val : v.adicCompletion F) = 1
      rw [localNormTwist_restrict_pow]
      exact congrArg (fun z : Circle ↦ (z : ℂ))
        (h xUnit.val (Multiplicative.toAdd.injective hx))
  refine ⟨hUnram', IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
  change orderOf ((ideleClassNormTwist (χ ^ e) 0).restrict v (u : v.adicCompletion F)) = f
  rw [localNormTwist_restrict_pow, ← Circle.coe_pow]
  exact (orderOf_injective Circle.coeHom Subtype.coe_injective ((finiteLocalCharacter χ v u) ^ e)).trans
    hValue

section ClassField

variable {E : Type*} [Field E] [NumberField E] [Algebra F E]
  [FiniteDimensional F E] [IsAbelianGalois F E]

private theorem finiteLocalCharacter_ker_eq_localNorm (χ : U𝔽)
    (hχ : (_root_.ideleClassNorm F E).range = χ.toMonoidHom.ker)
    (v : HeightOneSpectrum (𝓞 F)) :
    (finiteLocalCharacter χ v).ker =
      chosenFinitePlaceLocalNormSubgroup (K := F) (L := E) v := by
  ext x
  change (IdeleGroup.finitePlaceIdeleClass v x) ∈ χ.toMonoidHom.ker ↔ _
  rw [← hχ, ← globalNormResidueMonoidHom_ker F E]
  change x ∈ ((globalNormResidueMonoidHom F E).comp (IdeleGroup.finitePlaceIdeleClass v)).ker ↔ _
  rw [globalNormResidueMonoidHom_comp_finitePlaceIdeleClass (K := F) (L := E) v,
    chosenFinitePlaceArtinMonoidHom_ker (K := F) (L := E) v]

private theorem localNorm_valuations (v : HeightOneSpectrum (𝓞 F)) :
    (∀ x ∈ chosenFinitePlaceLocalNormSubgroup (K := F) (L := E) v,
      (v.asIdeal.inertiaDegIn (𝓞 E) : ℤ) ∣ (FiniteIdeleGroup.localOrder v x).toAdd) ∧
    (∃ x ∈ chosenFinitePlaceLocalNormSubgroup (K := F) (L := E) v,
      FiniteIdeleGroup.localOrder v x = Multiplicative.ofAdd (v.asIdeal.inertiaDegIn (𝓞 E) : ℤ)) := by
  classical
  let f := v.asIdeal.inertiaDegIn (𝓞 E)
  have hfibre (W : { W : HeightOneSpectrum (𝓞 E) // finitePlaceBelow (K := F) W = v }) :
      W.1.asIdeal.inertiaDeg (𝓞 F) = f := by
    let : W.1.asIdeal.LiesOver v.asIdeal :=
      ⟨by simpa only [finitePlaceBelow_asIdeal] using
        congrArg HeightOneSpectrum.asIdeal W.2.symm⟩
    exact (Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal W.1.asIdeal (E ≃ₐ[F] E)).symm
  constructor
  · intro x hx
    have hb := (finitePlaceIdele_mem_ideleNormSubgroup_iff_chosenLocalNorm
      (K := F) (L := E) v x).2 hx
    change IdeleGroup.finitePlaceIdele v x ∈ (IdeleGroup.norm F E).range at hb
    obtain ⟨b, hb⟩ := hb
    have hcomp := congrArg (fun a : IdeleGroup F ↦
      (FiniteIdeleGroup.localOrder v (IdeleGroup.finiteComponent v a)).toAdd) hb
    change (FiniteIdeleGroup.localOrder v (IdeleGroup.finiteComponent v
      (IdeleGroup.norm F E b))).toAdd =
      (FiniteIdeleGroup.localOrder v (IdeleGroup.finiteComponent v
        (IdeleGroup.finitePlaceIdele v x))).toAdd at hcomp
    rw [IdeleGroup.finitePlaceIdele_finiteComponent_same] at hcomp
    rw [← hcomp, IdeleGroup.finiteComponentOrder_norm]
    apply Finset.dvd_sum
    intro W _
    rw [hfibre W]
    exact dvd_mul_right _ _
  · let w := chosenFinitePlaceExtension (L := E) v
    let W : { W : HeightOneSpectrum (𝓞 E) // finitePlaceBelow (K := F) W = v } :=
      ⟨finitePlaceExtensionCentre (K := F) (L := E) v w,
        finitePlaceBelow_finitePlaceExtensionCentre (K := F) (L := E) v w⟩
    let : Algebra (v.adicCompletion F) (W.1.adicCompletion E) :=
      (finitePlaceAdicCompletionMap F E v W).toAlgebra
    let y := FiniteIdeleGroup.chosenLocalOrderSection W.1 1
    let x := LocalFieldTheory.normUnits (v.adicCompletion F) (W.1.adicCompletion E) y
    refine ⟨x, (finitePlaceIdele_mem_ideleNormSubgroup_iff_chosenLocalNorm
      (K := F) (L := E) v x).1 ?_, ?_⟩
    · change IdeleGroup.finitePlaceIdele v x ∈ (IdeleGroup.norm F E).range
      exact ⟨IdeleGroup.finitePlaceIdele W.1 y,
        IdeleGroup.norm_finitePlaceIdele_eq_finitePlaceIdele_normUnits
          (K := F) (L := E) v W y⟩
    · apply Multiplicative.toAdd.injective
      change (FiniteIdeleGroup.localOrder v x).toAdd = (f : ℤ)
      rw [show (FiniteIdeleGroup.localOrder v x).toAdd =
          (W.1.asIdeal.inertiaDeg (𝓞 F) : ℤ) * (FiniteIdeleGroup.localOrder W.1 y).toAdd from
        FiniteIdeleGroup.localOrder_normUnits F E v W y, hfibre W]
      simp only [y, FiniteIdeleGroup.localOrder_chosenLocalOrderSection, mul_one]

private theorem card_finiteLocalCharacter_range
    (χ : U𝔽) (hχ : (_root_.ideleClassNorm F E).range = χ.toMonoidHom.ker)
    (v : HeightOneSpectrum (𝓞 F)) :
    Nat.card (finiteLocalCharacter χ v).range =
      v.asIdeal.ramificationIdxIn (𝓞 E) * v.asIdeal.inertiaDegIn (𝓞 E) := by
  let ψ := finiteLocalCharacter χ v
  let φ := chosenFinitePlaceArtinMonoidHom (K := F) (L := E) v
  have hKer : ψ.ker = φ.ker := (finiteLocalCharacter_ker_eq_localNorm χ hχ v).trans
    (chosenFinitePlaceArtinMonoidHom_ker (K := F) (L := E) v).symm
  have hCard : Nat.card ψ.range = Nat.card φ.range := by
    let eqv := (QuotientGroup.quotientKerEquivRange ψ).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hKer).trans (QuotientGroup.quotientKerEquivRange φ))
    exact Nat.card_congr eqv.toEquiv
  let w := chosenFinitePlaceExtension (L := E) v
  let W := finitePlaceExtensionCentre (K := F) (L := E) v w
  let := finitePlaceMulAction F E
  have hD : finitePlaceDecompositionGroup (K := F) (L := E) v =
      MulAction.stabilizer (E ≃ₐ[F] E) W :=
    absoluteValueDecompositionGroup_eq_finitePlaceStabilizer (K := F) (L := E) v w
  have hunder : W.asIdeal.under (𝓞 F) = v.asIdeal := by
    simpa only [finitePlaceBelow_asIdeal] using congrArg HeightOneSpectrum.asIdeal
      (finitePlaceBelow_finitePlaceExtensionCentre (K := F) (L := E) v w)
  change Nat.card ψ.range = _
  rw [hCard, show φ.range = finitePlaceDecompositionGroup (K := F) (L := E) v from
    chosenFinitePlaceArtinMonoidHom_range (K := F) (L := E) v,
    hD, finitePlace_stabilizer_card_eq_localDegree F E W]
  unfold finiteLogPlaceLocalDegree
  rw [hunder]

private theorem cyclicLocalData_of_classField
    (χ : U𝔽) (hχ : (_root_.ideleClassNorm F E).range = χ.toMonoidHom.ker)
    (v : HeightOneSpectrum (𝓞 F)) :
    (∀ j : ℕ, (ideleClassNormTwist (χ ^ j) 0).IsUnramifiedAt v ↔
      v.asIdeal.ramificationIdxIn (𝓞 E) ∣ j) ∧
    IsPrimitiveRoot
      ((ideleClassNormTwist (χ ^ v.asIdeal.ramificationIdxIn (𝓞 E)) 0).localValue v)
      (v.asIdeal.inertiaDegIn (𝓞 E)) := by
  have he : 0 < v.asIdeal.ramificationIdxIn (𝓞 E) := Nat.pos_of_ne_zero
    (Ideal.ramificationIdxIn_ne_zero (B := 𝓞 E) (E ≃ₐ[F] E) (p := v.asIdeal))
  have hf : 0 < v.asIdeal.inertiaDegIn (𝓞 E) := Nat.pos_of_ne_zero
    (Ideal.inertiaDegIn_ne_zero (B := 𝓞 E) (E ≃ₐ[F] E) (p := v.asIdeal))
  have hCard := card_finiteLocalCharacter_range χ hχ v
  have hKer : (finiteLocalCharacter χ v).ker = chosenFinitePlaceLocalNormSubgroup
      (K := F) (L := E) v := finiteLocalCharacter_ker_eq_localNorm χ hχ v
  let : Finite (finiteLocalCharacter χ v).range :=
    Nat.finite_of_card_ne_zero (hCard.trans_ne (Nat.mul_pos he hf).ne')
  obtain ⟨hNormDiv, hNormLift⟩ := localNorm_valuations (E := E) v
  rw [← hKer] at hNormDiv hNormLift
  exact cyclicLocalData_of_valuation χ v hf hCard hNormDiv hNormLift

end ClassField

/-- Abelian Artin factorization of the Dedekind zeta function of the cyclic
class field associated with a finite-order idèle class character. -/
theorem finiteOrderDedekindZetaFactorization_from_classField
    (F : Type*) [Field F] [NumberField F] : Isolated.FiniteOrderDedekindZetaFactorization F := by
  intro χ hχ
  obtain ⟨E, hfinite, habelian, hNorm, hDegree⟩ := finiteOrderCharacter_classField_degree χ hχ
  let : FiniteDimensional F E := hfinite
  let : NumberField (↥E) := NumberField.of_module_finite F (↥E)
  let : IsAbelianGalois F E := habelian
  exact ⟨↥E, inferInstance, inferInstance, fun s ↦
    Isolated.dedekindZeta_factorization_of_cyclicLocalReciprocity χ hDegree
      (fun v ↦ (cyclicLocalData_of_classField χ hNorm v).1)
      (fun v ↦ (cyclicLocalData_of_classField χ hNorm v).2) s⟩

/-- The Dedekind zeta critical-line assertion for all number fields gives
the rational case of the unitary Hecke zero target, for every meromorphic
continuation of the Mathlib series. -/
theorem rationalHeckeLFunction_zeros_re_of_dedekindZeta
    (hDedekind : ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ),
      MeromorphicOn Z Set.univ → (∀ z : ℂ, 1 < z.re → Z z = dedekindZeta K z) →
      ∀ z : ℂ, 0 < z.re → z.re < 1 → 0 < meromorphicOrderAt Z z → z.re = 1 / 2)
    (χ : HeckeCharacter (𝓞 ℚ) ℚ) (hχ : ∀ x, ‖χ x‖ = 1)
    (f : ℂ → ℂ) (hf : MeromorphicOn f Set.univ)
    (heq : ∀ z : ℂ, 1 < z.re → f z = χ.LSeries z)
    (s : ℂ) (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (hzero : 0 < meromorphicOrderAt f s) : s.re = 1 / 2 := by
  let ψ := unitaryHeckeCharacterToPontryaginDual χ hχ
  rw [meromorphicOrderAt_finiteHeckeL_continuation ψ hf
    (fun z ↦ (heq z z.property).trans (finiteHeckeL_unitaryHeckeCharacter χ hχ z).symm) h₀] at hzero
  refine Isolated.rationalCompletedHeckeL_zero_re_of_dedekindZeta
    (finiteOrderDedekindZetaFactorization_from_classField ℚ) ?_ ψ h₀ h₁ hzero
  intro K _ _ z hz₀ hz₁ hz
  let χ₁ : PontryaginDual (NumberField.IdeleClassGroup (𝓞 K) K) := 1
  obtain ⟨Z, hZ, hZeq⟩ := finiteHeckeL_exists_continuation χ₁
  rw [← meromorphicOrderAt_finiteHeckeL_continuation χ₁ hZ.meromorphicOn hZeq hz₀] at hz
  exact hDedekind K Z hZ.meromorphicOn
    (fun w hw ↦ (hZeq ⟨w, hw⟩).trans (finiteHeckeL_one_eq_dedekindZeta ⟨w, hw⟩))
    z hz₀ hz₁ hz

end RiemannMasullo
