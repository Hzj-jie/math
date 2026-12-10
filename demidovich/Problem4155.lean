/-
Problem: Demidovich Problem 4155 (PDF p. 313 / book p. 301 — Multivariable Calculus)
Find the Newtonian gravitational potential of the homogeneous solid ball
  V(R) : ξ² + η² + ζ² ≤ R²  (R > 0)
of constant density ρ₀ ∈ ℝ at an arbitrary point P(x, y, z) ∈ ℝ³:
  u(x, y, z) = ∭_{V(R)} (ρ₀ / √((ξ - x)² + (η - y)² + (ζ - z)²)) dξ dη dζ.

Letting a = √(x² + y² + z²):
- For a > R (outside):    u(x, y, z) = (4 * π * ρ₀ * R^3) / (3 * a)
- For 0 ≤ a ≤ R (inside): u(x, y, z) = 2 * π * ρ₀ * (R^2 - a^2 / 3)

Lean version: leanprover/lean4:v4.36.0 (Lake 5.0.0)
Mathlib revision: v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/

module

public import Mathlib

set_option linter.style.header false

/-!
# Demidovich Problem 4155 — Gravitational Potential of a Homogeneous Ball

Formalization of the Newtonian potential of a homogeneous ball `V(R)` of radius `R > 0` and
constant density `ρ₀` at any point `P = (x, y, z) ∈ ℝ³` via:
1. Orthogonal reflection (`Submodule.reflection`) mapping `‖P‖ • e₂ ↦ P` to align `P` with
   `(0, 0, a)`.
2. Tonelli (`lintegral_prod`) slicing `ζ ∈ [-R, R]` and the 2D disk `ξ² + η² ≤ R² - ζ²`
   in `ℝ≥0∞`, handling the `1 / r` singularity when `a ≤ R` and yielding `IntegrableOn`
   simultaneously.
3. 2D polar coordinates (`lintegral_comp_polarCoord_symm`) on each horizontal disk slice.
4. Explicit 1D `ζ`-integration split into `I₁ - I₂`.

- Lean version: `leanprover/lean4:v4.36.0` (Lake `5.0.0`)
- Mathlib revision: `v4.36.0`
-/

open MeasureTheory Set
open scoped ENNReal

namespace Problem4155

/-! ### Coordinate Equivalences and Volume Preservation -/

private noncomputable def eucToSlice : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow))

private noncomputable def sliceToCart : ℝ × (ℝ × ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
  MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc

private noncomputable def cartToEuc : ℝ × ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  sliceToCart.symm.trans eucToSlice.symm

private lemma mp_eucToSlice : MeasurePreserving eucToSlice volume volume :=
  ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)))

private lemma mp_sliceToCart : MeasurePreserving sliceToCart volume volume :=
  volume_preserving_prodAssoc.comp Measure.measurePreserving_swap

private lemma mp_cartToEuc : MeasurePreserving cartToEuc volume volume :=
  mp_eucToSlice.symm.comp mp_sliceToCart.symm

private lemma eucToSlice_apply (v : EuclideanSpace ℝ (Fin 3)) :
    eucToSlice v = (v 2, (v 0, v 1)) := by
  simp only [eucToSlice, Fin.isValue]
  ext <;> rfl

private lemma eucToSlice_symm_coords (z x y : ℝ) :
    eucToSlice.symm (z, (x, y)) 0 = x ∧
      eucToSlice.symm (z, (x, y)) 1 = y ∧
      eucToSlice.symm (z, (x, y)) 2 = z := by
  have h := eucToSlice_apply (eucToSlice.symm (z, (x, y)))
  rw [eucToSlice.apply_symm_apply] at h
  rcases Prod.ext_iff.mp h with ⟨hz, hxy⟩
  rcases Prod.ext_iff.mp hxy with ⟨hx, hy⟩
  exact ⟨hx.symm, hy.symm, hz.symm⟩

private lemma cartToEuc_coords (x y z : ℝ) :
    cartToEuc (x, y, z) 0 = x ∧
      cartToEuc (x, y, z) 1 = y ∧
      cartToEuc (x, y, z) 2 = z := by
  have hslice : sliceToCart.symm (x, y, z) = (z, (x, y)) := rfl
  change eucToSlice.symm (sliceToCart.symm (x, y, z)) 0 = x ∧
    eucToSlice.symm (sliceToCart.symm (x, y, z)) 1 = y ∧
    eucToSlice.symm (sliceToCart.symm (x, y, z)) 2 = z
  rw [hslice]
  exact eucToSlice_symm_coords z x y

private lemma norm_sq_euc (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_euc (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  rw [← norm_sq_euc v, Real.sqrt_sq (norm_nonneg v)]

private lemma norm_sub_euc (v w : EuclideanSpace ℝ (Fin 3)) :
    ‖v - w‖ = Real.sqrt ((v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 + (v 2 - w 2) ^ 2) := by
  rw [norm_euc (v - w)]
  rfl

/-! ### Step 1: Rotation onto the `Oζ`-Axis -/

private noncomputable def e₂ : EuclideanSpace ℝ (Fin 3) :=
  eucToSlice.symm (1, (0, 0))

private lemma norm_e₂ : ‖e₂‖ = 1 := by
  rcases eucToSlice_symm_coords 1 0 0 with ⟨h0, h1, h2⟩
  change ‖eucToSlice.symm (1, (0, 0))‖ = 1
  rw [norm_euc, h0, h1, h2]
  norm_num

private lemma e₂_coords : e₂ 0 = 0 ∧ e₂ 1 = 0 ∧ e₂ 2 = 1 :=
  eucToSlice_symm_coords 1 0 0

private lemma lintegral_ball_rotate (R : ℝ) (P : EuclideanSpace ℝ (Fin 3)) :
    (∫⁻ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ENNReal.ofReal (1 / ‖v - P‖)) =
      ∫⁻ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ENNReal.ofReal (1 / ‖v - ‖P‖ • e₂‖) := by
  let Q : EuclideanSpace ℝ (Fin 3) := ‖P‖ • e₂
  have hQ_norm : ‖Q‖ = ‖P‖ := by
    dsimp only [Q]
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg P), norm_e₂, mul_one]
  let T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ℝ ∙ (Q - P))ᗮ.reflection
  have hTQ : T Q = P := Submodule.reflection_sub hQ_norm
  have hpre : T.toMeasurableEquiv ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
    ext v
    simp only [Set.mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv,
      Metric.mem_closedBall, dist_zero_right, T.norm_map]
  calc
    (∫⁻ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ENNReal.ofReal (1 / ‖v - P‖))
        = ∫⁻ v in T.toMeasurableEquiv ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
            ENNReal.ofReal (1 / ‖T v - P‖) := by
          exact (T.measurePreserving.setLIntegral_comp_preimage_emb
            T.toMeasurableEquiv.measurableEmbedding
            (fun v => ENNReal.ofReal (1 / ‖v - P‖))
            (Metric.closedBall 0 R)).symm
    _ = ∫⁻ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
          ENNReal.ofReal (1 / ‖v - Q‖) := by
          rw [hpre]
          refine setLIntegral_congr_fun measurableSet_closedBall (fun v _ => ?_)
          have hsub : ‖T v - P‖ = ‖v - Q‖ := by
            conv_lhs => rw [← hTQ, ← map_sub T v Q, T.norm_map]
          rw [hsub]

/-! ### Step 2: Slicing `ℝ³` into `ζ ∈ [-R, R]` and Horizontal 2D Disks -/

private lemma lintegral_ball_slice (R a : ℝ) (hR : 0 < R) :
    (∫⁻ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ENNReal.ofReal (1 / ‖v - a • e₂‖)) =
      ∫⁻ ζ in Set.Icc (-R) R,
        ∫⁻ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2 - ζ ^ 2},
          ENNReal.ofReal (1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - a) ^ 2)) := by
  let S_slice : Set (ℝ × (ℝ × ℝ)) :=
    {p | p.1 ∈ Set.Icc (-R) R ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 - p.1 ^ 2}
  let F : ℝ × (ℝ × ℝ) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (1 / Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2 + (p.1 - a) ^ 2))
  have hS_meas : MeasurableSet S_slice := by
    have h1 : MeasurableSet {p : ℝ × (ℝ × ℝ) | p.1 ∈ Set.Icc (-R) R} :=
      measurableSet_Icc.preimage measurable_fst
    have h2 : MeasurableSet {p : ℝ × (ℝ × ℝ) | p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 - p.1 ^ 2} :=
      (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
    exact h1.inter h2
  have hF_meas : Measurable F := by fun_prop
  have hpre : eucToSlice.symm ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R = S_slice := by
    ext ⟨ζ, ξ, η⟩
    rcases eucToSlice_symm_coords ζ ξ η with ⟨h0, h1, h2⟩
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, S_slice, Set.mem_ofPred_eq,
      Set.mem_Icc]
    have hnorm : ‖eucToSlice.symm (ζ, ξ, η)‖ ≤ R ↔ ξ ^ 2 + η ^ 2 + ζ ^ 2 ≤ R ^ 2 := by
      rw [← sq_le_sq₀ (norm_nonneg _) hR.le, norm_sq_euc, h0, h1, h2]
    rw [hnorm]
    constructor
    · intro h
      have hζ2 : ζ ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg ξ, sq_nonneg η]
      have hζabs : |ζ| ≤ R := by
        rw [← abs_of_nonneg hR.le]
        exact sq_le_sq.mp hζ2
      exact ⟨abs_le.mp hζabs, by linarith⟩
    · rintro ⟨_, hdisk⟩
      linarith
  have hcongr : ∀ p : ℝ × (ℝ × ℝ),
      ENNReal.ofReal (1 / ‖eucToSlice.symm p - a • e₂‖) = F p := by
    rintro ⟨ζ, ξ, η⟩
    rcases eucToSlice_symm_coords ζ ξ η with ⟨h0, h1, h2⟩
    rcases e₂_coords with ⟨he0, he1, he2⟩
    have hdist : ‖eucToSlice.symm (ζ, ξ, η) - a • e₂‖ =
        Real.sqrt (ξ ^ 2 + η ^ 2 + (ζ - a) ^ 2) := by
      rw [norm_sub_euc]
      simp [h0, h1, h2, he0, he1, he2]
    rw [hdist]
  calc
    (∫⁻ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ENNReal.ofReal (1 / ‖v - a • e₂‖))
        = ∫⁻ p in S_slice, F p := by
          rw [← mp_eucToSlice.symm.setLIntegral_comp_preimage_emb
            eucToSlice.symm.measurableEmbedding _ (Metric.closedBall 0 R), hpre]
          exact setLIntegral_congr_fun hS_meas (fun p _ => hcongr p)
    _ = ∫⁻ p, S_slice.indicator F p := (lintegral_indicator hS_meas _).symm
    _ = ∫⁻ ζ, ∫⁻ q, S_slice.indicator F (ζ, q) :=
          lintegral_prod _ (hF_meas.indicator hS_meas).aemeasurable
    _ = ∫⁻ ζ, (Set.Icc (-R) R).indicator (fun ζ =>
          ∫⁻ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2 - ζ ^ 2},
            ENNReal.ofReal (1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - a) ^ 2))) ζ := by
          refine lintegral_congr (fun ζ => ?_)
          by_cases hζ : ζ ∈ Set.Icc (-R) R
          · rw [Set.indicator_of_mem hζ]
            let D : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2 - ζ ^ 2}
            have hD : MeasurableSet D :=
              (isClosed_le (by fun_prop) continuous_const).measurableSet
            rw [← lintegral_indicator hD _]
            refine lintegral_congr (fun q => ?_)
            by_cases hq : q ∈ D
            · have hp : (ζ, q) ∈ S_slice := ⟨hζ, hq⟩
              rw [Set.indicator_of_mem hp, Set.indicator_of_mem hq]
            · have hp : (ζ, q) ∉ S_slice := fun h => hq (Set.mem_ofPred_eq.mp h).2
              rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hq]
          · rw [Set.indicator_of_notMem hζ]
            have hzero : (fun q : ℝ × ℝ => S_slice.indicator F (ζ, q)) = fun _ => 0 := by
              ext q
              exact Set.indicator_of_notMem (fun h => hζ (Set.mem_ofPred_eq.mp h).1) _
            rw [hzero, lintegral_zero]
    _ = ∫⁻ ζ in Set.Icc (-R) R,
          ∫⁻ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2 - ζ ^ 2},
            ENNReal.ofReal (1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - a) ^ 2)) :=
          lintegral_indicator measurableSet_Icc _

/-! ### Step 3: 2D Polar Coordinates on Each Horizontal Disk -/

private lemma lintegral_radial_Ioc {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    (∫⁻ r in Set.Ioc (0 : ℝ) s, ENNReal.ofReal (r / Real.sqrt (r ^ 2 + c ^ 2))) =
      ENNReal.ofReal (Real.sqrt (s ^ 2 + c ^ 2) - |c|) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [Set.Ioc_self, Measure.restrict_empty, lintegral_zero_measure, zero_pow two_ne_zero,
      zero_add, Real.sqrt_sq_eq_abs, sub_self, ENNReal.ofReal_zero]
  · by_cases hc : c = 0
    · subst hc
      have hcongr : Set.EqOn
          (fun r => ENNReal.ofReal (r / Real.sqrt (r ^ 2 + 0 ^ 2)))
          (fun _ => 1) (Set.Ioc 0 s) := by
        intro r hr
        dsimp only
        have hr_pos : 0 < r := hr.1
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr_pos.le, div_self hr_pos.ne',
          ENNReal.ofReal_one]
      rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_one, Real.volume_Ioc,
        sub_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hs_pos.le, abs_zero, sub_zero]
    · have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
      let f : ℝ → ℝ := fun r => r / Real.sqrt (r ^ 2 + c ^ 2)
      have hcont : Continuous f := by
        refine Continuous.div continuous_id (Real.continuous_sqrt.comp (by fun_prop)) ?_
        intro r
        exact (Real.sqrt_pos.mpr (by positivity)).ne'
      have hint : IntegrableOn f (Set.Ioc 0 s) :=
        (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 s)] f := by
        refine (ae_restrict_mem measurableSet_Ioc).mono (fun r hr => ?_)
        exact div_nonneg hr.1.le (Real.sqrt_nonneg _)
      have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) s,
          HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + c ^ 2)) (f r) r := by
        intro r _
        have hpos : r ^ 2 + c ^ 2 ≠ 0 := (by positivity : 0 < r ^ 2 + c ^ 2).ne'
        have hinner : HasDerivAt (fun t : ℝ => t ^ 2 + c ^ 2) (2 * r) r := by
          simpa using ((hasDerivAt_id r).pow 2).add_const (c ^ 2)
        have hsqrt := hinner.sqrt hpos
        refine hsqrt.congr_deriv ?_
        dsimp only [f]
        field_simp
      have hIoc_eq : ∫ r in Set.Ioc 0 s, f r = Real.sqrt (s ^ 2 + c ^ 2) - |c| := by
        rw [← intervalIntegral.integral_of_le hs_pos.le,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (hcont.continuousOn.intervalIntegrable_of_Icc hs_pos.le)]
        simp [Real.sqrt_sq_eq_abs]
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, hIoc_eq]

private lemma lintegral_disk_polar {R a ζ : ℝ} (hζ : ζ ∈ Set.Icc (-R) R) :
    (∫⁻ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2 - ζ ^ 2},
        ENNReal.ofReal (1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - a) ^ 2))) =
      ENNReal.ofReal (2 * Real.pi * (Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * ζ) - |ζ - a|)) := by
  have hR2 : 0 ≤ R ^ 2 - ζ ^ 2 := by
    have h1 : -R ≤ ζ := hζ.1
    have h2 : ζ ≤ R := hζ.2
    nlinarith
  let s : ℝ := Real.sqrt (R ^ 2 - ζ ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = R ^ 2 - ζ ^ 2 := Real.sq_sqrt hR2
  let D : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2 - ζ ^ 2}
  have hD_meas : MeasurableSet D :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  let G : ℝ × ℝ → ℝ≥0∞ :=
    fun q => ENNReal.ofReal (1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - a) ^ 2))
  let B : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) s ×ˢ Set.Ioo (-Real.pi) Real.pi
  let H : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (p.1 / Real.sqrt (p.1 ^ 2 + (ζ - a) ^ 2))
  have hB_meas : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Ioo
  have hB_sub : B ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact Set.prod_mono Set.Ioc_subset_Ioi_self Set.Subset.rfl
  have hH_meas : Measurable H := by fun_prop
  have hcongr_polar : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (D.indicator G) (polarCoord.symm p) = B.indicator H p := by
    rintro ⟨r, θ⟩ hp
    rw [polarCoord_target, Set.mem_prod] at hp
    have hr_pos : 0 < r := hp.1
    have hpolar_sq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      calc
        (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
            r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hmem_iff : polarCoord.symm (r, θ) ∈ D ↔ (r, θ) ∈ B := by
      simp only [D, B, polarCoord_symm_apply, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioc,
        hr_pos, true_and, hp.2, and_true, hpolar_sq, ← hs_sq]
      rw [sq_le_sq₀ hr_pos.le hs_nonneg]
    by_cases hmem : (r, θ) ∈ B
    · have hmemD : polarCoord.symm (r, θ) ∈ D := hmem_iff.mpr hmem
      rw [Set.indicator_of_mem hmemD, Set.indicator_of_mem hmem]
      dsimp only [G, H]
      rw [polarCoord_symm_apply, smul_eq_mul, hpolar_sq,
        ← ENNReal.ofReal_mul hr_pos.le, mul_one_div]
    · have hmemD : polarCoord.symm (r, θ) ∉ D := fun h => hmem (hmem_iff.mp h)
      rw [Set.indicator_of_notMem hmemD, Set.indicator_of_notMem hmem, smul_zero]
  have hs_id : s ^ 2 + (ζ - a) ^ 2 = R ^ 2 + a ^ 2 - 2 * a * ζ := by
    rw [hs_sq]
    ring
  calc
    (∫⁻ q in D, G q)
        = ∫⁻ q, D.indicator G q := (lintegral_indicator hD_meas _).symm
    _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • (D.indicator G) (polarCoord.symm p) :=
          (lintegral_comp_polarCoord_symm (D.indicator G)).symm
    _ = ∫⁻ p in polarCoord.target, B.indicator H p :=
          setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr_polar
    _ = ∫⁻ p in B ∩ polarCoord.target, H p := setLIntegral_indicator hB_meas _
    _ = ∫⁻ p in B, H p := by rw [Set.inter_eq_left.mpr hB_sub]
    _ = ∫⁻ r in Set.Ioc (0 : ℝ) s, ∫⁻ _θ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (r / Real.sqrt (r ^ 2 + (ζ - a) ^ 2)) :=
          setLIntegral_prod H hH_meas.aemeasurable
    _ = ∫⁻ r in Set.Ioc (0 : ℝ) s,
          ENNReal.ofReal (r / Real.sqrt (r ^ 2 + (ζ - a) ^ 2)) *
            volume (Set.Ioo (-Real.pi) Real.pi) := by
          refine setLIntegral_congr_fun measurableSet_Ioc (fun r _ => ?_)
          exact setLIntegral_const _ _
    _ = volume (Set.Ioo (-Real.pi) Real.pi) *
          ∫⁻ r in Set.Ioc (0 : ℝ) s, ENNReal.ofReal (r / Real.sqrt (r ^ 2 + (ζ - a) ^ 2)) := by
          rw [lintegral_mul_const _ (by fun_prop : Measurable fun r : ℝ =>
            ENNReal.ofReal (r / Real.sqrt (r ^ 2 + (ζ - a) ^ 2))), mul_comm]
    _ = ENNReal.ofReal (2 * Real.pi) *
          ENNReal.ofReal (Real.sqrt (s ^ 2 + (ζ - a) ^ 2) - |ζ - a|) := by
          rw [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, lintegral_radial_Ioc hs_nonneg (ζ - a)]
    _ = ENNReal.ofReal (2 * Real.pi * (Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * ζ) - |ζ - a|)) := by
          rw [← ENNReal.ofReal_mul (by positivity), hs_id]

/-! ### Step 4: Outer `ζ`-Integral on `[-R, R]` -/

private noncomputable def potentialValue (R a : ℝ) : ℝ :=
  if R < a then 4 * Real.pi * R ^ 3 / (3 * a)
  else 2 * Real.pi * (R ^ 2 - a ^ 2 / 3)

private lemma potentialValue_nonneg {R a : ℝ} (hR : 0 < R) (ha : 0 ≤ a) :
    0 ≤ potentialValue R a := by
  dsimp only [potentialValue]
  split_ifs with h
  · positivity
  · have hle : a ≤ R := le_of_not_gt h
    have ha2 : a ^ 2 ≤ R ^ 2 := sq_le_sq₀ ha hR.le |>.mpr hle
    nlinarith [Real.pi_pos]

private lemma integral_I₁_eq {R a : ℝ} (hR : 0 < R) (ha : 0 ≤ a) :
    ∫ ζ in (-R)..R, Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * ζ) =
      if a = 0 then 2 * R ^ 2
      else ((R + a) ^ 3 - |R - a| ^ 3) / (3 * a) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [ite_true]
    have hcongr : ∀ ζ : ℝ, Real.sqrt (R ^ 2 + 0 ^ 2 - 2 * 0 * ζ) = R := fun ζ => by
      simp [Real.sqrt_sq hR.le]
    simp_rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · rw [ite_eq_right ha_pos.ne']
    let w : ℝ → ℝ := fun ζ => R ^ 2 + a ^ 2 - 2 * a * ζ
    let F : ℝ → ℝ := fun ζ => -(1 / (3 * a)) * (w ζ * Real.sqrt (w ζ))
    have hcont : ContinuousOn (fun ζ => Real.sqrt (w ζ)) (Set.Icc (-R) R) := by fun_prop
    have hderiv : ∀ ζ ∈ Set.Ioo (-R) R, HasDerivAt F (Real.sqrt (w ζ)) ζ := by
      intro ζ hζ
      have hw_pos : 0 < w ζ := by
        have h1 : -R < ζ := hζ.1
        have h2 : ζ < R := hζ.2
        have hRζ : 0 < R ^ 2 - ζ ^ 2 := by nlinarith
        dsimp only [w]
        nlinarith [sq_nonneg (ζ - a)]
      have hsqrt_pos : 0 < Real.sqrt (w ζ) := Real.sqrt_pos.mpr hw_pos
      have hsqrt_sq : Real.sqrt (w ζ) * Real.sqrt (w ζ) = w ζ := Real.mul_self_sqrt hw_pos.le
      have hw_deriv : HasDerivAt w (-2 * a) ζ := by
        have h1 := (hasDerivAt_const ζ (R ^ 2 + a ^ 2)).fun_sub
          ((hasDerivAt_id ζ).const_mul (2 * a))
        exact h1.congr_deriv (by ring)
      have hmul_deriv : HasDerivAt (fun t : ℝ => t * Real.sqrt t)
          (1 * Real.sqrt (w ζ) + w ζ * (1 / (2 * Real.sqrt (w ζ)))) (w ζ) :=
        (hasDerivAt_id (w ζ)).mul ((hasDerivAt_id (w ζ)).sqrt hw_pos.ne')
      have hcomp := (hmul_deriv.comp ζ hw_deriv).const_mul (-(1 / (3 * a)))
      refine hcomp.congr_deriv ?_
      have hne : Real.sqrt (w ζ) ≠ 0 := hsqrt_pos.ne'
      have ha_ne : a ≠ 0 := ha_pos.ne'
      field_simp
      linarith [hsqrt_sq]
    have hF_cont : Continuous F := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by linarith) hderiv
      (hcont.intervalIntegrable_of_Icc (by linarith))
      hF_cont.continuousAt.continuousWithinAt
      hF_cont.continuousAt.continuousWithinAt]
    have hw_negR : w (-R) = (R + a) ^ 2 := by dsimp only [w]; ring
    have hw_posR : w R = (R - a) ^ 2 := by dsimp only [w]; ring
    have h1 : Real.sqrt (w (-R)) = R + a := by rw [hw_negR, Real.sqrt_sq (by linarith)]
    have h2 : Real.sqrt (w R) = |R - a| := by rw [hw_posR, Real.sqrt_sq_eq_abs]
    have h3 : (R - a) ^ 2 = |R - a| ^ 2 := (sq_abs (R - a)).symm
    dsimp only [F]
    rw [h1, h2, hw_negR, hw_posR, h3]
    field_simp [ha_pos.ne']
    ring

private lemma integral_I₂_eq {R a : ℝ} (hR : 0 < R) (ha : 0 ≤ a) :
    ∫ ζ in (-R)..R, |ζ - a| =
      if R < a then 2 * a * R else R ^ 2 + a ^ 2 := by
  split_ifs with hgt
  · have hcongr : Set.EqOn (fun ζ => |ζ - a|) (fun ζ => a - ζ) (Set.uIcc (-R) R) := by
      intro ζ hζ
      dsimp only
      rw [Set.uIcc_of_le (by linarith)] at hζ
      rw [abs_of_nonpos (by linarith [hζ.2])]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ ζ ∈ Set.uIcc (-R) R, HasDerivAt (fun t : ℝ => a * t - t ^ 2 / 2) (a - ζ) ζ := by
      intro ζ _
      have ht2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) ζ ζ := by
        simpa [mul_comm] using (((hasDerivAt_id ζ).pow 2).div_const (2 : ℝ))
      simpa using ((hasDerivAt_id ζ).const_mul a).fun_sub ht2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ => a - t).intervalIntegrable (-R) R)]
    ring
  · have ha_le : a ≤ R := le_of_not_gt hgt
    have hcont : Continuous (fun ζ : ℝ => |ζ - a|) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-R) a) (hcont.intervalIntegrable a R)]
    have hleft_eq : Set.EqOn (fun ζ => |ζ - a|) (fun ζ => a - ζ) (Set.uIcc (-R) a) := by
      intro ζ hζ
      dsimp only
      rw [Set.uIcc_of_le (by linarith)] at hζ
      rw [abs_of_nonpos (by linarith [hζ.2])]
      ring
    have hright_eq : Set.EqOn (fun ζ => |ζ - a|) (fun ζ => ζ - a) (Set.uIcc a R) := by
      intro ζ hζ
      dsimp only
      rw [Set.uIcc_of_le ha_le] at hζ
      exact abs_of_nonneg (by linarith [hζ.1])
    have hleft : ∫ ζ in (-R)..a, |ζ - a| = (R + a) ^ 2 / 2 := by
      rw [intervalIntegral.integral_congr hleft_eq]
      have hderiv : ∀ ζ ∈ Set.uIcc (-R) a,
          HasDerivAt (fun t : ℝ => a * t - t ^ 2 / 2) (a - ζ) ζ := by
        intro ζ _
        have ht2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) ζ ζ := by
          simpa [mul_comm] using (((hasDerivAt_id ζ).pow 2).div_const (2 : ℝ))
        simpa using ((hasDerivAt_id ζ).const_mul a).fun_sub ht2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ => a - t).intervalIntegrable (-R) a)]
      ring
    have hright : ∫ ζ in a..R, |ζ - a| = (R - a) ^ 2 / 2 := by
      rw [intervalIntegral.integral_congr hright_eq]
      have hderiv : ∀ ζ ∈ Set.uIcc a R,
          HasDerivAt (fun t : ℝ => t ^ 2 / 2 - a * t) (ζ - a) ζ := by
        intro ζ _
        have ht2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) ζ ζ := by
          simpa [mul_comm] using (((hasDerivAt_id ζ).pow 2).div_const (2 : ℝ))
        simpa using ht2.fun_sub ((hasDerivAt_id ζ).const_mul a)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ => t - a).intervalIntegrable a R)]
      ring
    rw [hleft, hright]
    ring

private lemma lintegral_zeta_eq {R a : ℝ} (hR : 0 < R) (ha : 0 ≤ a) :
    (∫⁻ ζ in Set.Icc (-R) R,
        ENNReal.ofReal (2 * Real.pi * (Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * ζ) - |ζ - a|))) =
      ENNReal.ofReal (potentialValue R a) := by
  let f₁ : ℝ → ℝ := fun ζ => Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * ζ)
  let f₂ : ℝ → ℝ := fun ζ => |ζ - a|
  let h : ℝ → ℝ := fun ζ => 2 * Real.pi * (f₁ ζ - f₂ ζ)
  have hcont_f₁ : ContinuousOn f₁ (Set.Icc (-R) R) := by fun_prop
  have hcont_f₂ : ContinuousOn f₂ (Set.Icc (-R) R) := by fun_prop
  have hcont : ContinuousOn h (Set.Icc (-R) R) := by fun_prop
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc (-R) R)] h := by
    refine (ae_restrict_mem measurableSet_Icc).mono (fun ζ hζ => ?_)
    have hζ2 : ζ ^ 2 ≤ R ^ 2 := by
      have h1 : -R ≤ ζ := hζ.1
      have h2 : ζ ≤ R := hζ.2
      nlinarith
    have hsq : |ζ - a| ^ 2 ≤ R ^ 2 + a ^ 2 - 2 * a * ζ := by
      rw [sq_abs]
      linarith
    have hle : |ζ - a| ≤ f₁ ζ := by
      rw [← Real.sqrt_sq (abs_nonneg (ζ - a))]
      exact Real.sqrt_le_sqrt hsq
    dsimp only [h, f₂]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hle)
  have hint_eq : ∫ ζ in Set.Icc (-R) R, h ζ =
      2 * Real.pi * ((∫ ζ in (-R)..R, f₁ ζ) - ∫ ζ in (-R)..R, f₂ ζ) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    dsimp only [h]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        (hcont_f₁.intervalIntegrable_of_Icc (by linarith))
        (hcont_f₂.intervalIntegrable_of_Icc (by linarith))]
  have hval : 2 * Real.pi * ((∫ ζ in (-R)..R, f₁ ζ) - ∫ ζ in (-R)..R, f₂ ζ) =
      potentialValue R a := by
    dsimp only [f₁, f₂]
    rw [integral_I₁_eq hR ha, integral_I₂_eq hR ha]
    dsimp only [potentialValue]
    by_cases hgt : R < a
    · have ha_pos : 0 < a := hR.trans hgt
      have habs : |R - a| = a - R := by
        rw [abs_of_neg (by linarith)]
        ring
      rw [ite_eq_right ha_pos.ne', ite_eq_left hgt, ite_eq_left hgt, habs]
      field_simp [ha_pos.ne']
      ring
    · have ha_le : a ≤ R := le_of_not_gt hgt
      rw [ite_eq_right hgt, ite_eq_right hgt]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp
        ring
      · have habs : |R - a| = R - a := abs_of_nonneg (by linarith)
        rw [ite_eq_right ha_pos.ne', habs]
        field_simp [ha_pos.ne']
        ring
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc hnonneg, hint_eq, hval]

/-! ### Main Evaluation in Euclidean Space and Cartesian `ℝ³` -/

private lemma lintegral_ball_euclidean {R : ℝ} (hR : 0 < R) (P : EuclideanSpace ℝ (Fin 3)) :
    (∫⁻ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ENNReal.ofReal (1 / ‖v - P‖)) =
      ENNReal.ofReal (potentialValue R ‖P‖) := by
  calc
    (∫⁻ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ENNReal.ofReal (1 / ‖v - P‖))
        = ∫⁻ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
            ENNReal.ofReal (1 / ‖v - ‖P‖ • e₂‖) := lintegral_ball_rotate R P
    _ = ∫⁻ ζ in Set.Icc (-R) R,
          ∫⁻ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2 - ζ ^ 2},
            ENNReal.ofReal (1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - ‖P‖) ^ 2)) :=
          lintegral_ball_slice R ‖P‖ hR
    _ = ∫⁻ ζ in Set.Icc (-R) R,
          ENNReal.ofReal
            (2 * Real.pi * (Real.sqrt (R ^ 2 + ‖P‖ ^ 2 - 2 * ‖P‖ * ζ) - |ζ - ‖P‖|)) := by
          refine setLIntegral_congr_fun measurableSet_Icc (fun ζ hζ => lintegral_disk_polar hζ)
    _ = ENNReal.ofReal (potentialValue R ‖P‖) := lintegral_zeta_eq hR (norm_nonneg P)

private lemma integrableOn_inv_ball_euclidean
    {R : ℝ} (hR : 0 < R) (P : EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => 1 / ‖v - P‖)
      (Metric.closedBall 0 R) := by
  refine (lintegral_ofReal_ne_top_iff_integrable ?_ ?_).mp ?_
  · exact (by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin 3) =>
      1 / ‖v - P‖).aestronglyMeasurable
  · exact ae_of_all _ (fun v => by positivity)
  · rw [lintegral_ball_euclidean hR P]
    exact ENNReal.ofReal_ne_top

end Problem4155

/-- Integrability of the Newtonian gravitational kernel `ρ₀ / ‖v - P‖` on the closed ball
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R`, including at interior points `‖P‖ ≤ R`. -/
public theorem integrableOn_gravitationalPotential_ball_euclidean
    {R ρ₀ : ℝ} (hR : 0 < R) (P : EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => ρ₀ / ‖v - P‖)
      (Metric.closedBall 0 R) :=
  ((Problem4155.integrableOn_inv_ball_euclidean hR P).const_mul ρ₀).congr
    (ae_of_all _ fun _ => mul_one_div ρ₀ _)

private lemma Problem4155.integral_ball_euclidean
    {R ρ₀ : ℝ} (hR : 0 < R) (P : EuclideanSpace ℝ (Fin 3)) :
    ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ρ₀ / ‖v - P‖ =
      ρ₀ * Problem4155.potentialValue R ‖P‖ := by
  have h1_val : ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, 1 / ‖v - P‖ =
      Problem4155.potentialValue R ‖P‖ := by
    have hnn : 0 ≤ᵐ[volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)]
        (fun v : EuclideanSpace ℝ (Fin 3) => 1 / ‖v - P‖) :=
      ae_of_all _ (fun v => by positivity)
    have hmeas : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin 3) => 1 / ‖v - P‖)
        (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)) :=
      (by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin 3) =>
        1 / ‖v - P‖).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, Problem4155.lintegral_ball_euclidean hR P,
      ENNReal.toReal_ofReal (Problem4155.potentialValue_nonneg hR (norm_nonneg P))]
  calc
    ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ρ₀ / ‖v - P‖
        = ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ρ₀ * (1 / ‖v - P‖) := by
          simp_rw [mul_one_div]
    _ = ρ₀ * ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, 1 / ‖v - P‖ :=
          MeasureTheory.integral_const_mul ρ₀ _
    _ = ρ₀ * Problem4155.potentialValue R ‖P‖ := by rw [h1_val]

/-- Demidovich Problem 4155 (Euclidean form, outside `R < ‖P‖`):
`∫ v in Metric.closedBall 0 R, ρ₀ / ‖v - P‖ = 4 * π * ρ₀ * R ^ 3 / (3 * ‖P‖)`. -/
public theorem gravitationalPotential_ball_outside_euclidean
    {R ρ₀ : ℝ} (hR : 0 < R) {P : EuclideanSpace ℝ (Fin 3)} (ha : R < ‖P‖) :
    ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ρ₀ / ‖v - P‖ =
      4 * Real.pi * ρ₀ * R ^ 3 / (3 * ‖P‖) := by
  rw [Problem4155.integral_ball_euclidean hR P, Problem4155.potentialValue, ite_eq_left ha]
  ring

/-- Demidovich Problem 4155 (Euclidean form, inside/boundary `‖P‖ ≤ R`):
`∫ v in Metric.closedBall 0 R, ρ₀ / ‖v - P‖ = 2 * π * ρ₀ * (R ^ 2 - ‖P‖ ^ 2 / 3)`. -/
public theorem gravitationalPotential_ball_inside_euclidean
    {R ρ₀ : ℝ} (hR : 0 < R) {P : EuclideanSpace ℝ (Fin 3)} (ha : ‖P‖ ≤ R) :
    ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ρ₀ / ‖v - P‖ =
      2 * Real.pi * ρ₀ * (R ^ 2 - ‖P‖ ^ 2 / 3) := by
  rw [Problem4155.integral_ball_euclidean hR P, Problem4155.potentialValue,
    ite_eq_right (not_lt.mpr ha)]
  ring

namespace Problem4155

private lemma cart_preimage_ball {R : ℝ} (hR : 0 < R) :
    cartToEuc ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R =
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2} := by
  ext ⟨ξ, η, ζ⟩
  rcases cartToEuc_coords ξ η ζ with ⟨h0, h1, h2⟩
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]
  rw [← sq_le_sq₀ (norm_nonneg _) hR.le, norm_sq_euc, h0, h1, h2]

private lemma cart_dist (x y z : ℝ) (p : ℝ × ℝ × ℝ) :
    ‖cartToEuc p - cartToEuc (x, y, z)‖ =
      Real.sqrt ((p.1 - x) ^ 2 + (p.2.1 - y) ^ 2 + (p.2.2 - z) ^ 2) := by
  rcases cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨hp0, hp1, hp2⟩
  rcases cartToEuc_coords x y z with ⟨hx0, hx1, hx2⟩
  rw [norm_sub_euc, hp0, hp1, hp2, hx0, hx1, hx2]

private lemma cart_norm (x y z : ℝ) :
    ‖cartToEuc (x, y, z)‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  rcases cartToEuc_coords x y z with ⟨h0, h1, h2⟩
  rw [norm_euc, h0, h1, h2]

private lemma cart_integral_bridge {R ρ₀ x y z : ℝ} (hR : 0 < R) :
    (∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2},
        ρ₀ / Real.sqrt ((p.1 - x) ^ 2 + (p.2.1 - y) ^ 2 + (p.2.2 - z) ^ 2)) =
      ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ρ₀ / ‖v - cartToEuc (x, y, z)‖ := by
  rw [← cart_preimage_ball hR]
  simp_rw [← cart_dist x y z]
  exact mp_cartToEuc.setIntegral_preimage_emb cartToEuc.measurableEmbedding
    (fun v => ρ₀ / ‖v - cartToEuc (x, y, z)‖) (Metric.closedBall 0 R)

end Problem4155

/-- Integrability of the Cartesian Newtonian gravitational kernel on `{ξ² + η² + ζ² ≤ R²}` for
any `R > 0`, `ρ₀ : ℝ`, and evaluation point `(x, y, z) : ℝ × ℝ × ℝ`. -/
public theorem integrableOn_gravitationalPotential_ball (R ρ₀ x y z : ℝ) (hR : 0 < R) :
    IntegrableOn
      (fun p : ℝ × ℝ × ℝ =>
        ρ₀ / Real.sqrt ((p.1 - x) ^ 2 + (p.2.1 - y) ^ 2 + (p.2.2 - z) ^ 2))
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2} := by
  have heuc := integrableOn_gravitationalPotential_ball_euclidean (ρ₀ := ρ₀) hR
    (Problem4155.cartToEuc (x, y, z))
  have hcomp := (Problem4155.mp_cartToEuc.integrableOn_comp_preimage
    Problem4155.cartToEuc.measurableEmbedding
    (f := fun v : EuclideanSpace ℝ (Fin 3) => ρ₀ / ‖v - Problem4155.cartToEuc (x, y, z)‖)
    (s := Metric.closedBall 0 R)).mpr heuc
  rw [Problem4155.cart_preimage_ball hR] at hcomp
  refine hcomp.congr_fun ?_ (isClosed_le (by fun_prop) continuous_const).measurableSet
  · intro p _
    simp [Function.comp_apply, Problem4155.cart_dist]

/-- Demidovich Problem 4155 (outside the ball, `R < √(x² + y² + z²)`):
`∭_{ξ² + η² + ζ² ≤ R²} (ρ₀ / √((ξ - x)² + (η - y)² + (ζ - z)²)) dξ dη dζ =`
`(4 * π * ρ₀ * R ^ 3) / (3 * √(x² + y² + z²))`. -/
public theorem gravitationalPotential_ball_outside {R ρ₀ x y z : ℝ} (hR : 0 < R)
    (ha : R < Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) :
    (∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2},
      ρ₀ / Real.sqrt ((p.1 - x) ^ 2 + (p.2.1 - y) ^ 2 + (p.2.2 - z) ^ 2)) =
    4 * Real.pi * ρ₀ * R ^ 3 / (3 * Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) := by
  have ha' : R < ‖Problem4155.cartToEuc (x, y, z)‖ := by
    simpa [Problem4155.cart_norm] using ha
  rw [Problem4155.cart_integral_bridge hR,
    gravitationalPotential_ball_outside_euclidean hR ha', Problem4155.cart_norm]

/-- Demidovich Problem 4155 (inside or on the ball, `√(x² + y² + z²) ≤ R`):
`∭_{ξ² + η² + ζ² ≤ R²} (ρ₀ / √((ξ - x)² + (η - y)² + (ζ - z)²)) dξ dη dζ =`
`2 * π * ρ₀ * (R ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2) / 3)`. -/
public theorem gravitationalPotential_ball_inside {R ρ₀ x y z : ℝ} (hR : 0 < R)
    (ha : Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ≤ R) :
    (∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2},
      ρ₀ / Real.sqrt ((p.1 - x) ^ 2 + (p.2.1 - y) ^ 2 + (p.2.2 - z) ^ 2)) =
    2 * Real.pi * ρ₀ * (R ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2) / 3) := by
  have ha' : ‖Problem4155.cartToEuc (x, y, z)‖ ≤ R := by
    simpa [Problem4155.cart_norm] using ha
  have hnorm_sq : ‖Problem4155.cartToEuc (x, y, z)‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
    rw [Problem4155.cart_norm, Real.sq_sqrt (by positivity)]
  rw [Problem4155.cart_integral_bridge hR,
    gravitationalPotential_ball_inside_euclidean hR ha', hnorm_sq]
