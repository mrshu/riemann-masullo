module

public import RiemannMasullo.Ch14_ZerosHecke.Comparisons
public import RiemannMasullo.Ch08_SchauderBasesZeta.Sec1b
import RiemannMasullo.AppA_AlgebraicNT.Sec2
import RiemannMasullo.ForMathlib.Topology.Algebra.Group.CompactOpen
import RiemannMasullo.ForMathlib.Topology.Algebra.Group.Units
import RiemannMasullo.ForMathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Dedekind zeta factorization and transfer of Hecke zeros

These reductions connect cyclic Euler-factor decompositions and imaginary
norm shifts to Dedekind zeta. The separate class-field library supplies
the local reciprocity hypotheses for finite-order characters.
-/

@[expose] public noncomputable section

open Filter IsDedekindDomain NumberField Set Topology
open scoped BigOperators NNReal NumberField.AdeleRing

namespace RiemannMasullo.Isolated

section DedekindFactorization

variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]

local notation "U[" K "]" => PontryaginDual (IdeleClassGroup (𝓞 K) K)
local notation "halfPlane" => Complex.re ⁻¹' Ioi (1 : ℝ)

/-- The completed function has no pole in the open critical strip, including
for the characters obtained by a purely imaginary norm twist. -/
private theorem continuedCompletedHeckeL_analyticAt_criticalStrip
    (χ : U[F]) {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    AnalyticAt ℂ (continuedCompletedHeckeL χ) s := by
  obtain ⟨hm, he⟩ := continuedCompletedHeckeL_spec χ
  by_cases hχ : χ.toMonoidHom.comp (ideleClassNorm F).ker.subtype = 1
  · obtain ⟨t, ⟨_, _, _, ha⟩, _⟩ :=
      completedHeckeL_continuation_simplePoles χ _ hm he hχ
    apply ha s
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · intro h
      rw [h] at h₀
      simp [Complex.mul_re] at h₀
    · intro h
      rw [h] at h₁
      simp [Complex.mul_re] at h₁
  · exact (completedHeckeL_continuation_entire χ _ hm he hχ).analyticAt s

/-- The reciprocal Euler denominators associated to each character of a cyclic
Frobenius group multiply to `1 - x ^ f`. Repeating the character list for
each of the `g` primes above the base prime gives the stated power. -/
theorem cyclicEulerFactorProduct {a : ℂ} {f : ℕ} (hf : 0 < f)
    (ha : IsPrimitiveRoot a f) (x : ℂ) (g : ℕ) :
    ∏ j ∈ Finset.range (f * g), (1 - a ^ j * x) = (1 - x ^ f) ^ g := by
  classical
  have hbase : ∏ j ∈ Finset.range f, (1 - a ^ j * x) = 1 - x ^ f := by
    by_cases hx : x = 0
    · simp [hx, hf.ne']
    have hroots : ∏ j ∈ Finset.range f, (x⁻¹ - a ^ j) = (x⁻¹) ^ f - 1 := by
      have hsplit := IsAlgClosed.splits (Polynomial.X ^ f - Polynomial.C (1 : ℂ))
      have h := hsplit.eval_eq_prod_roots_of_monic (Polynomial.monic_X_pow_sub_C 1 hf.ne') x⁻¹
      change _ = ((Polynomial.nthRoots f (1 : ℂ)).map (x⁻¹ - ·)).prod at h
      rw [ha.nthRoots_eq (one_pow f : (1 : ℂ) ^ f = 1), Multiset.map_map] at h
      rw [Finset.prod_eq_multiset_prod, Finset.range_val]
      simpa only [Function.comp_apply, mul_one, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] using h.symm
    calc
      _ = ∏ j ∈ Finset.range f, (x⁻¹ - a ^ j) * x := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [sub_mul, inv_mul_cancel₀ hx]
      _ = 1 - x ^ f := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hroots, sub_mul,
          ← mul_pow, inv_mul_cancel₀ hx, one_pow, one_mul]
  induction g with
  | zero => simp
  | succ g hg =>
    rw [Nat.mul_succ, Finset.prod_range_add, hg, pow_succ]
    congr 1
    calc
      _ = ∏ j ∈ Finset.range f, (1 - a ^ j * x) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [pow_add, pow_mul, ha.pow_eq_one, one_pow, one_mul]
      _ = _ := hbase

private theorem prod_range_ite_dvd_eq {M : Type*} [CommMonoid M]
    (e n : ℕ) (he : 0 < e) (u : ℕ → M) :
    (∏ j ∈ Finset.range (e * n), if e ∣ j then u (j / e) else 1) =
      ∏ j ∈ Finset.range n, u j := by
  classical
  rw [← Finset.prod_filter]
  symm
  apply Finset.prod_bij (fun j _ ↦ e * j)
  · intro j hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) he),
        dvd_mul_right e j⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left he h
  · intro j hj
    obtain ⟨hj, k, rfl⟩ := Finset.mem_filter.mp hj
    exact ⟨k, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left (Finset.mem_range.mp hj)), rfl⟩
  · intro j hj
    rw [Nat.mul_div_cancel_left _ he]

/-- The Euler-factor comparison at one place of a cyclic extension.
Here `e` and `f` are the ramification index and residue degree, and `g`
is the number of primes above the base place. Only character powers
divisible by `e` contribute. Their values are powers of the primitive
`f`-th root supplied by the unramified character on Frobenius. -/
theorem hasProd_cyclicLocalEulerFactors
    (χ : U[F]) (v : HeightOneSpectrum (𝓞 F))
    (π : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 F))
    [Fintype {w // π w = v}] {e f g : ℕ} (he : 0 < e) (hf : 0 < f)
    {a : ℂ} (ha : IsPrimitiveRoot a f)
    (hCard : Fintype.card {w // π w = v} = g)
    (hNorm : ∀ w : {w // π w = v}, w.1.asIdeal.absNorm = v.asIdeal.absNorm ^ f)
    (hUnram : ∀ j, (ideleClassNormTwist (χ ^ j) 0).IsUnramifiedAt v ↔ e ∣ j)
    (hValue : ∀ j, e ∣ j → (ideleClassNormTwist (χ ^ j) 0).localValue v = a ^ (j / e))
    (s : ℂ) :
    HasProd (fun w : {w // π w = v} ↦ (1 - (w.1.asIdeal.absNorm : ℂ) ^ (-s))⁻¹)
      (∏ j ∈ Finset.range (e * (f * g)), finiteHeckeEulerFactor (χ ^ j) v s) := by
  classical
  let x : ℂ := (v.asIdeal.absNorm : ℂ) ^ (-s)
  have hUp (w : {w // π w = v}) : (w.1.asIdeal.absNorm : ℂ) ^ (-s) = x ^ f := by
    rw [hNorm w, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  have hDown (j : ℕ) : finiteHeckeEulerFactor (χ ^ j) v s =
      if e ∣ j then (1 - a ^ (j / e) * x)⁻¹ else 1 := by
    by_cases hj : e ∣ j
    · simp [finiteHeckeEulerFactor, (hUnram j).2 hj, hValue j hj, hj, x]
    · simp [finiteHeckeEulerFactor, hj, mt (hUnram j).1 hj]
  convert hasProd_fintype
    (fun w : {w // π w = v} ↦ (1 - (w.1.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) using 1
  simp only [hDown, hUp, Finset.prod_const, Finset.card_univ, hCard]
  rw [prod_range_ite_dvd_eq e (f * g) he (fun k ↦ (1 - a ^ k * x)⁻¹),
    Finset.prod_inv_distrib, cyclicEulerFactorProduct hf ha x g, inv_pow]

/-- The absolutely convergent Euler products give the global factorization
once each product over the primes above a base prime matches its local
Hecke factors. The same grouping works over ramified primes. -/
theorem dedekindZeta_factorization_of_localEulerFactors
    {ι : Type*} (S : Finset ι) (χ : ι → U[F])
    (π : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 F))
    (hLocal : ∀ (v : HeightOneSpectrum (𝓞 F)) (s : halfPlane),
      HasProd (fun w : {w // π w = v} ↦ (1 - (w.1.asIdeal.absNorm : ℂ) ^ (-(s : ℂ)))⁻¹)
        (∏ j ∈ S, finiteHeckeEulerFactor (χ j) v s))
    (s : halfPlane) :
    dedekindZeta E s = ∏ j ∈ S, finiteHeckeL (χ j) s := by
  have hE := (Equiv.sigmaFiberEquiv π).hasProd_iff.2 (dedekindZeta_hasProd E s.property)
  have hGrouped := hE.sigma fun v ↦ hLocal v s
  have hF := hasProd_prod (s := S) fun j _ ↦ finiteHeckeL_hasProd (χ j) s
  exact hGrouped.unique hF

private theorem localValue_zero_normTwist_pow (χ : U[F]) (v : HeightOneSpectrum (𝓞 F))
    (k : ℕ) :
    (ideleClassNormTwist (χ ^ k) 0).localValue v = (ideleClassNormTwist χ 0).localValue v ^ k := by
  let val : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
  let π := val.exists_isUniformizer_of_isCyclic_of_nontrivial.choose
  let u := Units.mk0 (π : v.adicCompletion F)
    val.exists_isUniformizer_of_isCyclic_of_nontrivial.choose_spec.ne_zero
  change (ideleClassNormTwist (χ ^ k) 0).restrict v (u : v.adicCompletion F) =
    (ideleClassNormTwist χ 0).restrict v (u : v.adicCompletion F) ^ k
  rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe,
    HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
  let c := IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u
  change ((χ ^ k) c : ℂ) * _ ^ (0 : ℂ) = ((χ c : ℂ) * _ ^ (0 : ℂ)) ^ k
  simp only [Complex.cpow_zero, mul_one]
  rw [show (χ ^ k) c = χ c ^ k from ContinuousMonoidHom.pow_apply χ k c, Circle.coe_pow]

/-- For a candidate cyclic class field of `χ`, the local character powers
trivial on inertia and the order of the associated Frobenius value suffice
for the finite Artin factorization. The norms and number of primes above
each base prime follow from the fundamental identity for Galois extensions. -/
theorem dedekindZeta_factorization_of_cyclicLocalReciprocity
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (χ : U[F])
    (hDegree : orderOf χ = Module.finrank F E)
    (hInertia : ∀ (v : HeightOneSpectrum (𝓞 F)) (j : ℕ),
      (ideleClassNormTwist (χ ^ j) 0).IsUnramifiedAt v ↔ v.asIdeal.ramificationIdxIn (𝓞 E) ∣ j)
    (hFrobenius : ∀ v : HeightOneSpectrum (𝓞 F),
      IsPrimitiveRoot
        ((ideleClassNormTwist (χ ^ v.asIdeal.ramificationIdxIn (𝓞 E)) 0).localValue v)
        (v.asIdeal.inertiaDegIn (𝓞 E)))
    (s : halfPlane) :
    dedekindZeta E s = ∏ j ∈ Finset.range (orderOf χ), finiteHeckeL (χ ^ j) s := by
  classical
  apply dedekindZeta_factorization_of_localEulerFactors _ _ (HeightOneSpectrum.under (𝓞 F)) _ s
  intro v z
  let W := {w : HeightOneSpectrum (𝓞 E) // w.under (𝓞 F) = v}
  let overEquiv : W ≃ v.asIdeal.primesOver (𝓞 E) :=
    { toFun := fun w ↦ ⟨w.1.asIdeal, w.1.isPrime,
        ⟨congrArg HeightOneSpectrum.asIdeal w.2.symm⟩⟩
      invFun := fun w ↦ ⟨⟨w.1, w.2.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot w.2⟩,
        HeightOneSpectrum.ext w.2.2.over.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let : Fintype (v.asIdeal.primesOver (𝓞 E)) :=
    (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 E)).fintype
  let : Fintype W := Fintype.ofEquiv _ overEquiv.symm
  let e := v.asIdeal.ramificationIdxIn (𝓞 E)
  let f := v.asIdeal.inertiaDegIn (𝓞 E)
  let g := (v.asIdeal.primesOver (𝓞 E)).ncard
  have he : 0 < e := Nat.pos_of_ne_zero
    (Ideal.ramificationIdxIn_ne_zero (B := 𝓞 E) (E ≃ₐ[F] E) (p := v.asIdeal))
  have hf : 0 < f := Nat.pos_of_ne_zero
    (Ideal.inertiaDegIn_ne_zero (B := 𝓞 E) (E ≃ₐ[F] E) (p := v.asIdeal))
  have hCard : Fintype.card W = g :=
    (Fintype.card_congr overEquiv).trans (Set.fintypeCard_eq_ncard _)
  have hIndex : e * (f * g) = orderOf χ := calc
    _ = g * (e * f) := by ac_rfl
    _ = _ := (Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
      v.asIdeal (𝓞 E) (E ≃ₐ[F] E)).trans ((IsGalois.card_aut_eq_finrank F E).trans hDegree.symm)
  have hNorm (w : W) : w.1.asIdeal.absNorm = v.asIdeal.absNorm ^ f := by
    let : w.1.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal w.2.symm⟩
    change w.1.asIdeal.absNorm = v.asIdeal.absNorm ^ v.asIdeal.inertiaDegIn (𝓞 E)
    rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.1.asIdeal (E ≃ₐ[F] E)]
    exact (Ideal.absNorm_pow_inertiaDeg v.asIdeal w.1.asIdeal).symm
  rw [← hIndex]
  refine hasProd_cyclicLocalEulerFactors χ v (HeightOneSpectrum.under (𝓞 F)) he hf
    (hFrobenius v) hCard hNorm (hInertia v) (fun j hj ↦ ?_) z
  conv_lhs => rw [← Nat.mul_div_cancel' hj, pow_mul]
  exact localValue_zero_normTwist_pow (χ ^ e) v (j / e)

/-- If the Dedekind zeta function factors into finite unitary Hecke L-functions
on the half-plane of absolute convergence, the completed zeta
multiplicity in the open strip dominates each completed Hecke multiplicity.
The archimedean factors need no conductor comparison. -/
theorem continuedCompletedHeckeL_order_le_of_dedekindZeta_factorization
    {ι : Type*} (S : Finset ι) (χ : ι → U[F]) {i : ι} (hi : i ∈ S)
    (hfactor : ∀ s : halfPlane, dedekindZeta E s = ∏ j ∈ S, finiteHeckeL (χ j) s)
    {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    meromorphicOrderAt (continuedCompletedHeckeL (χ i)) s ≤
      meromorphicOrderAt (continuedCompletedHeckeL (1 : U[E])) s := by
  let f (j : ι) := (finiteHeckeL_exists_continuation (χ j)).choose
  have hf (j : ι) : MeromorphicNFOn (f j) univ ∧
      ∀ z : halfPlane, f j z = finiteHeckeL (χ j) z :=
    (finiteHeckeL_exists_continuation (χ j)).choose_spec
  obtain ⟨Z, hZ, hZeq⟩ := finiteHeckeL_exists_continuation (1 : U[E])
  let P (z : ℂ) := ∏ j ∈ S, f j z
  have hP : MeromorphicOn P univ := fun z hz ↦ by
    have hPfun : P = ∏ j ∈ S, f j := funext fun x ↦ (Finset.prod_apply x S f).symm
    rw [hPfun]
    exact MeromorphicAt.prod fun j _ ↦ ((hf j).1 hz).meromorphicAt
  have heq : Z =ᶠ[𝓝[≠] s] P := meromorphicContinuation_eventuallyEq
    hZ.meromorphicOn hP (fun z hz ↦ by
      rw [show Z z = finiteHeckeL (1 : U[E]) ⟨z, hz⟩ from hZeq ⟨z, hz⟩,
        finiteHeckeL_one_eq_dedekindZeta, hfactor ⟨z, hz⟩]
      exact Finset.prod_congr rfl fun j _ ↦ ((hf j).2 ⟨z, hz⟩).symm) s
  have ho (j : ι) : meromorphicOrderAt (f j) s =
      meromorphicOrderAt (continuedCompletedHeckeL (χ j)) s :=
    meromorphicOrderAt_finiteHeckeL_continuation (χ j) (hf j).1.meromorphicOn (hf j).2 h₀
  calc
    _ = meromorphicOrderAt (f i) s := (ho i).symm
    _ ≤ ∑ j ∈ S, meromorphicOrderAt (f j) s :=
      Finset.single_le_sum (fun j _ ↦ (ho j).symm ▸
        (continuedCompletedHeckeL_analyticAt_criticalStrip (χ j) h₀ h₁).meromorphicOrderAt_nonneg) hi
    _ = meromorphicOrderAt P s :=
      (meromorphicOrderAt_fun_prod fun j _ ↦ ((hf j).1 (mem_univ s)).meromorphicAt).symm
    _ = meromorphicOrderAt Z s := (meromorphicOrderAt_congr heq).symm
    _ = _ := meromorphicOrderAt_finiteHeckeL_continuation (1 : U[E]) hZ.meromorphicOn hZeq h₀

/-- The factor indexed by the character itself transfers to the Dedekind
zeta function of its cyclic class field. The displayed equality is
the classical abelian Artin factorization after the reciprocity identification. -/
theorem continuedCompletedHeckeL_zero_re_of_cyclic_dedekindZeta
    (χ : U[F]) {n : ℕ} (hn : 1 < n)
    (hfactor : ∀ s : halfPlane, dedekindZeta E s =
      ∏ j ∈ Finset.range n, finiteHeckeL (χ ^ j) s)
    (hE : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      0 < meromorphicOrderAt (continuedCompletedHeckeL (1 : U[E])) s →
        s.re = 1 / 2)
    {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (hzero : 0 < meromorphicOrderAt (continuedCompletedHeckeL χ) s) :
    s.re = 1 / 2 := by
  apply hE s h₀ h₁
  have hm := continuedCompletedHeckeL_order_le_of_dedekindZeta_factorization
    (Finset.range n) (fun j ↦ χ ^ j) (Finset.mem_range.mpr hn) hfactor h₀ h₁
  exact hzero.trans_le (by simpa only [pow_one] using hm)


/-- Classical input: abelian Artin factorization and Artin reciprocity.
For a finite-order character, the zeta function of the cyclic class field of its
kernel factors into the finite Hecke functions of its successive powers.
See Cogdell, L-functions and non-abelian class field theory, p. 4. -/
def FiniteOrderDedekindZetaFactorization.{u} (K : Type u) [Field K] [NumberField K] : Prop :=
  ∀ (χ : U[K]), IsOfFinOrder χ →
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L),
      ∀ s : halfPlane, dedekindZeta L s =
        ∏ j ∈ Finset.range (orderOf χ), finiteHeckeL (χ ^ j) s

/-- It suffices to control the Dedekind zeta functions to obtain
the critical-line conclusion for all finite-order Hecke characters. -/
theorem finiteOrderCompletedHeckeL_zero_re_of_dedekindZeta.{u}
    {K₀ : Type u} [Field K₀] [NumberField K₀]
    (hfactor : FiniteOrderDedekindZetaFactorization K₀)
    (hDedekind : ∀ (K : Type u) [Field K] [NumberField K] (s : ℂ),
      0 < s.re → s.re < 1 → 0 < meromorphicOrderAt (continuedCompletedHeckeL (1 : U[K])) s →
        s.re = 1 / 2)
    (χ : U[K₀]) (hχ : IsOfFinOrder χ) {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (hzero : 0 < meromorphicOrderAt (continuedCompletedHeckeL χ) s) :
    s.re = 1 / 2 := by
  by_cases h : χ = 1
  · subst χ
    exact hDedekind K₀ s h₀ h₁ hzero
  · obtain ⟨L, hFL, hNL, hL⟩ := hfactor χ hχ
    let : Field L := hFL
    let : NumberField L := hNL
    have hn : 1 < orderOf χ := lt_of_le_of_ne hχ.orderOf_pos
      (fun he ↦ h (orderOf_eq_one_iff.mp he.symm))
    exact continuedCompletedHeckeL_zero_re_of_cyclic_dedekindZeta χ hn hL
      (hDedekind L) h₀ h₁ hzero

/-- The completed chart translation also holds when the source has nontrivial
finite order or nontrivial archimedean type. -/
theorem continuedCompletedHeckeL_unitary_normTwist (χ ψ : U[F]) (t : ℝ)
    (ht : ideleClassNormTwist ψ 0 = ideleClassNormTwist χ (Complex.I * (t : ℂ))) (s : ℂ) :
    continuedCompletedHeckeL ψ s = continuedCompletedHeckeL χ (s + Complex.I * (t : ℂ)) := by
  let a := Complex.I * (t : ℂ)
  let L (z : ℂ) := continuedCompletedHeckeL χ (z + a)
  have hL : MeromorphicNFOn L Set.univ := fun z _ ↦
    ((continuedCompletedHeckeL_spec χ).1 (Set.mem_univ (z + a))).comp_analyticAt
      (g := fun w : ℂ ↦ w + a) (by fun_prop)
  apply congrFun (eq_of_agree_rightHalf (continuedCompletedHeckeL_spec ψ).1 hL 1 ?_) s
  intro z hz
  have hz' : 1 < (z + a).re := by simpa [a, Complex.add_re, Complex.mul_re] using hz
  change continuedCompletedHeckeL ψ z = continuedCompletedHeckeL χ (z + a)
  rw [(continuedCompletedHeckeL_spec ψ).2 ⟨z, hz⟩,
    (continuedCompletedHeckeL_spec χ).2 ⟨z + a, hz'⟩]
  exact completedHeckeL_unitary_normTwist χ ψ t ht ⟨z, hz⟩

/-- A critical-line theorem for finite-order characters extends to unitary
characters of Galois type by translating the ordinate. -/
theorem galoisTypeCompletedHeckeL_zero_re_of_finiteOrder
    (hFinite : ∀ (χ : U[F]), IsOfFinOrder χ → ∀ {s : ℂ},
      0 < s.re → s.re < 1 → 0 < meromorphicOrderAt (continuedCompletedHeckeL χ) s →
        s.re = 1 / 2)
    (ψ : U[F]) (hψ : IsGaloisType (ideleClassNormTwist ψ 0)) {s : ℂ}
    (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (hzero : 0 < meromorphicOrderAt (continuedCompletedHeckeL ψ) s) : s.re = 1 / 2 := by
  obtain ⟨χ, a, hχ, hrepr⟩ := hψ
  have hre : 0 = a.re := by
    rw [← Complex.zero_re, ← quasiCharacterAbscissa_ideleClassNormTwist ψ 0,
      hrepr, quasiCharacterAbscissa_ideleClassNormTwist]
  have ha : a = Complex.I * (a.im : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← hre]
  let b := Complex.I * (a.im : ℂ)
  have hb : (s + b).re = s.re := by simp [b, Complex.add_re, Complex.mul_re]
  have hshift : continuedCompletedHeckeL ψ = continuedCompletedHeckeL χ ∘ (· + b) :=
    funext (continuedCompletedHeckeL_unitary_normTwist χ ψ a.im (ha ▸ hrepr))
  rw [hshift, meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt] at hzero
  exact hb.symm.trans (hFinite χ hχ (hb ▸ h₀) (hb ▸ h₁) hzero)

private theorem finiteOrder_of_compact_totallyDisconnected_character {G : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (ψ : G →ₜ* Circle) : IsOfFinOrder ψ := by
  let coeCircle : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
  let c := coeCircle.comp ψ
  have hU : c ⁻¹' Metric.ball (1 : ℂ) 1 ∈ 𝓝 (1 : G) := by
    apply c.continuous.continuousAt.preimage_mem_nhds
    change Metric.ball (1 : ℂ) 1 ∈ 𝓝 (c 1)
    rw [show c 1 = (1 : ℂ) from c.map_one]
    exact Metric.ball_mem_nhds _ zero_lt_one
  obtain ⟨H, hK, hsub⟩ := exists_compact_openSubgroup_sub_mem_nhds hU
  let : CompactSpace H := isCompact_iff_compactSpace.mp hK
  let f := c.toMonoidHom.comp H.toSubgroup.subtype
  have hf : f = 1 := monoidHom_eq_one_of_compact_range_subset_ball f
    (isCompact_range (c.continuous.comp continuous_subtype_val))
    (by rintro _ ⟨z, rfl⟩; exact hsub z.property)
  let n := Nat.card (G ⧸ H.toSubgroup)
  have hn : 0 < n := Nat.card_pos
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ContinuousMonoidHom.ext ?_⟩
  intro x
  have hm : x ^ n ∈ H := (QuotientGroup.eq_one_iff (x ^ n)).mp (by
    change QuotientGroup.mk' H.toSubgroup (x ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one')
  have hx : c (x ^ n) = 1 := DFunLike.congr_fun hf (⟨x ^ n, hm⟩ : H)
  have hx' : ψ x ^ n = 1 := by
    apply Circle.ext
    change (↑(ψ (x ^ n)) : ℂ) = 1 at hx
    simpa only [map_pow, Circle.coe_one, Circle.coe_pow] using hx
  exact (ContinuousMonoidHom.pow_apply ψ n x).trans hx'

private abbrev rationalFiniteIntegralUnits := (v : HeightOneSpectrum (𝓞 ℚ)) → (v.adicCompletionIntegers ℚ)ˣ
local notation "RatC" => NumberField.IdeleClassGroup (𝓞 ℚ) ℚ

/-- The rational idele class coordinates carry the idelic norm to the projection
onto the positive real coordinate. -/
private theorem ratClassCoord_norm
    (e : (ℝ≥0ˣ × rationalFiniteIntegralUnits) ≃ₜ* RatC)
    (hE : ∀ t h, ∃ g : IdeleGroup (𝓞 ℚ) ℚ,
      InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
        (g.val.1 Rat.infinitePlace) = t.val ∧
      (∀ v, g.val.2 v = (h v).val.val) ∧ e (t, h) = QuotientGroup.mk g)
    (t : ℝ≥0ˣ) (z : rationalFiniteIntegralUnits) : ideleClassNorm ℚ (e (t,z)) = t := by
  obtain ⟨g, hi, hf, he⟩ := hE t z
  rw [he]
  change ideleNorm ℚ g = t
  apply Units.ext
  apply NNReal.coe_injective
  rw [((ideleNorm_spec ℚ).1 g).2, Fintype.prod_subsingleton _ Rat.infinitePlace]
  have hfin (v : HeightOneSpectrum (𝓞 ℚ)) : ‖g.val.2 v‖ = 1 := by
    rw [hf]
    apply Valued.toNormedField.norm_eq_one_iff.mpr
    apply (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
      (a := Units.map (v.adicCompletionIntegers ℚ).subtype.toMonoidHom (z v))).mp
    exact ⟨(z v).val.property, (z v).inv.property⟩
  rw [finprod_eq_one_of_forall_eq_one hfin, mul_one]
  have hnorm := (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
      Rat.isReal_infinitePlace).norm_map_of_map_zero (map_zero _) (g.val.1 Rat.infinitePlace)
  rw [← hnorm, hi]
  simp [InfinitePlace.mult, Rat.isReal_infinitePlace]

/-- Every rational unitary idèle class character is an imaginary norm twist
of a finite-order one. -/
theorem rationalUnitaryChar_isGaloisType (ψ : PontryaginDual RatC) :
    IsGaloisType (ideleClassNormTwist ψ 0) := by
  obtain ⟨e, hE⟩ := ratIdeleClassGroup_decomposition
  let ι : rationalFiniteIntegralUnits →ₜ* RatC :=
    ⟨e.toMonoidHom.comp (MonoidHom.inr _ _), e.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let ιA : ℝ≥0ˣ →ₜ* RatC :=
    ⟨e.toMonoidHom.comp (MonoidHom.inl _ _), e.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let P : RatC →ₜ* rationalFiniteIntegralUnits := ⟨(MonoidHom.snd _ _).comp e.symm.toMonoidHom,
    continuous_snd.comp e.symm.continuous⟩
  let ρ := ψ.comp ι
  let η := ρ.comp P
  let (v : HeightOneSpectrum (𝓞 ℚ)) : CompactSpace (v.adicCompletionIntegers ℚ) :=
    compactSpace_adicCompletionIntegers v
  let (v : HeightOneSpectrum (𝓞 ℚ)) : CompactSpace (v.adicCompletionIntegers ℚ)ˣ :=
    compactSpace_units_of_compactSpace _
  let (v : HeightOneSpectrum (𝓞 ℚ)) : TotallyDisconnectedSpace (v.adicCompletionIntegers ℚ)ˣ :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  obtain ⟨n, hn, hw⟩ := (finiteOrder_of_compact_totallyDisconnected_character ρ).exists_pow_eq_one
  have hη : IsOfFinOrder η := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ContinuousMonoidHom.ext fun x ↦ ?_⟩
    rw [ContinuousMonoidHom.pow_apply]
    change ρ (P x) ^ n = 1
    rw [← ContinuousMonoidHom.pow_apply, hw]
    rfl
  let α := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp (ψ.comp ιA)
  obtain ⟨a, ⟨_, hα⟩, _⟩ := existsUnique_unitaryComplexPower α (fun r ↦ Circle.norm_coe _)
  refine ⟨η, a, hη, ContinuousMonoidHom.ext fun c ↦ ?_⟩
  obtain ⟨⟨t,z⟩,rfl⟩ := e.surjective c
  have hsplit : e (t,z) = e (t,1) * e (1,z) := by rw [← map_mul]; simp
  have hEval : η (e (t,z)) = ψ (e (1,z)) := by
    change ψ (e (1,(e.symm (e (t,z))).2)) = _
    simp
  have hA : (ψ (e (t,1)) : ℂ) = (t.val : ℂ) ^ a := hα t
  change (ψ (e (t,z)) : ℂ) * _ ^ (0 : ℂ) =
    (η (e (t,z)) : ℂ) * (((ideleClassNorm ℚ (e (t,z)) : ℝ≥0) : ℝ) : ℂ) ^ a
  rw [Complex.cpow_zero, mul_one, ratClassCoord_norm e hE, hEval, hsplit,
    map_mul, Circle.coe_mul, hA, mul_comm]

/-- The Dedekind zeta critical-line assertion in all number fields gives
that assertion in every rational unitary chart once its cyclic Artin
factorization has been established. -/
theorem rationalCompletedHeckeL_zero_re_of_dedekindZeta
    (hfactor : FiniteOrderDedekindZetaFactorization ℚ)
    (hDedekind : ∀ (K : Type) [Field K] [NumberField K] (s : ℂ),
      0 < s.re → s.re < 1 → 0 < meromorphicOrderAt (continuedCompletedHeckeL
        (1 : PontryaginDual (NumberField.IdeleClassGroup (𝓞 K) K))) s → s.re = 1 / 2)
    (ψ : PontryaginDual RatC) {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (hzero : 0 < meromorphicOrderAt (continuedCompletedHeckeL ψ) s) : s.re = 1 / 2 := by
  exact galoisTypeCompletedHeckeL_zero_re_of_finiteOrder
    (fun χ hχ _ h₀ h₁ hzero ↦
      finiteOrderCompletedHeckeL_zero_re_of_dedekindZeta hfactor hDedekind
        χ hχ h₀ h₁ hzero)
    ψ (rationalUnitaryChar_isGaloisType ψ) h₀ h₁ hzero

end DedekindFactorization

end RiemannMasullo.Isolated
