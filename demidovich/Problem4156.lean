/-
Problem: Demidovich Problem 4156 (PDF p. 313 / book p. 301 — Multivariable Calculus)
Find the Newtonian gravitational potential of the spherical shell
  V(R₁, R₂) : R₁² ≤ ξ² + η² + ζ² ≤ R₂²  (0 ≤ R₁ ≤ R₂)
with radial density ρ(ξ, η, ζ) = f(√(ξ² + η² + ζ²)) (f continuous on [R₁, R₂]) at P(x, y, z) ∈ ℝ³:
  u(x, y, z) = ∭_{V(R₁, R₂)} (f(√(ξ² + η² + ζ²)) / √((ξ - x)² + (η - y)² + (ζ - z)²)) dξ dη dζ.

Letting a = √(x² + y² + z²):
- Unified form (0 < a):      u = 4π ∫_{R₁}^{R₂} min(R² / a, R) f(R) dR
- Inner cavity (a ≤ R₁):     u = 4π ∫_{R₁}^{R₂} R f(R) dR
- Inside shell (R₁ ≤ a ≤ R₂, 0 < a):
                             u = (4π / a) ∫_{R₁}^{a} R² f(R) dR + 4π ∫_{a}^{R₂} R f(R) dR
- Outside shell (R₂ ≤ a, 0 < a):
                             u = (4π / a) ∫_{R₁}^{R₂} R² f(R) dR

Lean version: leanprover/lean4:v4.36.0 (Lake 5.0.0)
Mathlib revision: v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/

module

public import Mathlib

set_option linter.style.header false

/-!
# Demidovich Problem 4156 — Gravitational Potential of a Spherical Shell

Formalization of the Newtonian gravitational potential of a radially symmetric spherical shell
`V(R₁, R₂)` (`0 ≤ R₁ ≤ R₂`) with continuous density profile `f : ℝ → ℝ` on `[R₁, R₂]` at an
arbitrary point `P = (x, y, z) ∈ ℝ³`:
1. Rotate `P` onto `‖P‖ • e₂` via orthogonal reflection (`Submodule.reflection_sub`).
2. Decompose `f = f⁺ - f⁻` into nonnegative continuous profiles and reduce in `ℝ≥0∞` (`lintegral`)
   via double 2D polar coordinates (`lintegral_comp_polarCoord_symm`) corresponding to spherical
   coordinates `ξ = R sin θ cos φ`, `η = R sin θ sin φ`, `ζ = R cos θ` with Jacobian `R² sin θ`.
3. Evaluate `φ ∈ (-π, π)` (`2π`) and `θ ∈ (0, π)` via uniform bound `h ≤ 1 / √(a * R)` and FTC.
4. Derive `IntegrableOn`, the unified `min (R² / a) R` formula, and the three explicit regions.

- Lean version: `leanprover/lean4:v4.36.0` (Lake `5.0.0`)
- Mathlib revision: `v4.36.0`
-/

open MeasureTheory Set
open scoped ENNReal

namespace Problem4156

/-! ### Coordinate Equivalences and Orthogonal Rotation -/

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

private noncomputable def e₂ : EuclideanSpace ℝ (Fin 3) :=
  eucToSlice.symm (1, (0, 0))

private lemma e₂_coords : e₂ 0 = 0 ∧ e₂ 1 = 0 ∧ e₂ 2 = 1 :=
  eucToSlice_symm_coords 1 0 0

private lemma norm_e₂ : ‖e₂‖ = 1 := by
  rcases e₂_coords with ⟨h0, h1, h2⟩
  rw [norm_euc, h0, h1, h2]
  norm_num

private def shellEuc (R₁ R₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | R₁ ≤ ‖v‖ ∧ ‖v‖ ≤ R₂}

private lemma measurableSet_shellEuc (R₁ R₂ : ℝ) : MeasurableSet (shellEuc R₁ R₂) :=
  (isClosed_le continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet

private lemma lintegral_shell_rotate (R₁ R₂ : ℝ) (g : ℝ → ℝ) (P : EuclideanSpace ℝ (Fin 3)) :
    (∫⁻ v in shellEuc R₁ R₂, ENNReal.ofReal (g ‖v‖ / ‖v - P‖)) =
      ∫⁻ v in shellEuc R₁ R₂, ENNReal.ofReal (g ‖v‖ / ‖v - ‖P‖ • e₂‖) := by
  let Q : EuclideanSpace ℝ (Fin 3) := ‖P‖ • e₂
  have hQ_norm : ‖Q‖ = ‖P‖ := by
    dsimp only [Q]
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg P), norm_e₂, mul_one]
  let T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ℝ ∙ (Q - P))ᗮ.reflection
  have hTQ : T Q = P := Submodule.reflection_sub hQ_norm
  have hpre : T.toMeasurableEquiv ⁻¹' shellEuc R₁ R₂ = shellEuc R₁ R₂ := by
    ext v
    simp only [Set.mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv, shellEuc,
      Set.mem_ofPred_eq, T.norm_map]
  calc
    (∫⁻ v in shellEuc R₁ R₂, ENNReal.ofReal (g ‖v‖ / ‖v - P‖))
        = ∫⁻ v in T.toMeasurableEquiv ⁻¹' shellEuc R₁ R₂,
            ENNReal.ofReal (g ‖T v‖ / ‖T v - P‖) := by
          exact (T.measurePreserving.setLIntegral_comp_preimage_emb
            T.toMeasurableEquiv.measurableEmbedding
            (fun v => ENNReal.ofReal (g ‖v‖ / ‖v - P‖)) (shellEuc R₁ R₂)).symm
    _ = ∫⁻ v in shellEuc R₁ R₂, ENNReal.ofReal (g ‖v‖ / ‖v - Q‖) := by
          rw [hpre]
          refine setLIntegral_congr_fun (measurableSet_shellEuc R₁ R₂) (fun v _ => ?_)
          have hsub : ‖T v - P‖ = ‖v - Q‖ := by
            conv_lhs => rw [← hTQ, ← map_sub T v Q, T.norm_map]
          rw [T.norm_map, hsub]

/-! ### Step 3: Inner `θ`-Integral in Spherical Coordinates -/

private lemma sin_pos_iff_mem_Ioo_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    0 < Real.sin θ ↔ θ ∈ Set.Ioo 0 Real.pi := by
  constructor
  · intro hsin
    refine ⟨?_, hθ.2⟩
    by_contra hle
    have hnonpos := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hle) hθ.1.le
    linarith
  · exact fun h => Real.sin_pos_of_pos_of_lt_pi h.1 h.2

private lemma lintegral_theta_Ioo {R a : ℝ} (hR : 0 < R) (ha : 0 ≤ a) :
    (∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin θ / Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * R * Real.cos θ))) =
      ENNReal.ofReal (if a = 0 then 2 / R else ((R + a) - |R - a|) / (a * R)) := by
  let w : ℝ → ℝ := fun θ => R ^ 2 + a ^ 2 - 2 * a * R * Real.cos θ
  let h : ℝ → ℝ := fun θ => Real.sin θ / Real.sqrt (w θ)
  have hIoc_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) Real.pi)] h := by
    refine (ae_restrict_mem measurableSet_Ioc).mono (fun θ hθ => ?_)
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2) (Real.sqrt_nonneg _)
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [ite_true]
    have hcongr : Set.EqOn h (fun θ => Real.sin θ / R) (Set.Icc 0 Real.pi) := by
      intro θ _
      dsimp only [h, w]
      simp [Real.sqrt_sq hR.le]
    have hint_sin : IntervalIntegrable (fun θ => Real.sin θ / R) volume 0 Real.pi :=
      (by fun_prop : Continuous fun θ => Real.sin θ / R).intervalIntegrable 0 Real.pi
    have hint : IntegrableOn h (Set.Ioc 0 Real.pi) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
      exact hint_sin.congr (fun θ hθ => by
        rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
        exact (hcongr (Set.Ioc_subset_Icc_self hθ)).symm)
    have hval : ∫ θ in (0 : ℝ)..Real.pi, h θ = 2 / R := by
      have hcongr_uIcc : Set.EqOn h (fun θ => Real.sin θ / R) (Set.uIcc 0 Real.pi) := by
        intro θ hθ
        rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
        exact hcongr hθ
      rw [intervalIntegral.integral_congr hcongr_uIcc]
      have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
          HasDerivAt (fun t : ℝ => -Real.cos t / R) (Real.sin θ / R) θ := by
        intro θ _
        simpa using ((Real.hasDerivAt_cos θ).neg.div_const R)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_sin]
      simp
      ring
    rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint hIoc_nonneg,
      ← intervalIntegral.integral_of_le Real.pi_pos.le, hval]
  · rw [ite_eq_right ha_pos.ne']
    have hbound : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ‖h θ‖ ≤ 1 / Real.sqrt (a * R) := by
      intro θ hθ
      rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
      · simp [h]
      · rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
        · simp [h]
        · have hhalf_pos : 0 < θ / 2 := by linarith
          have hhalf_lt : θ / 2 < Real.pi / 2 := by linarith
          have hsin_half : 0 < Real.sin (θ / 2) :=
            Real.sin_pos_of_pos_of_lt_pi hhalf_pos (by linarith [Real.pi_pos])
          have hcos_half_le : Real.cos (θ / 2) ≤ 1 := Real.cos_le_one (θ / 2)
          have hsin_eq : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
            conv_lhs => rw [← mul_div_cancel₀ θ two_ne_zero, Real.sin_two_mul]
          have hcos_eq : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
            have hc := Real.cos_two_mul' (θ / 2)
            rw [mul_div_cancel₀ θ two_ne_zero] at hc
            linarith [Real.cos_sq_add_sin_sq (θ / 2)]
          have hw_ge : (2 * Real.sqrt (a * R) * Real.sin (θ / 2)) ^ 2 ≤ w θ := by
            have hsq : Real.sqrt (a * R) ^ 2 = a * R := Real.sq_sqrt (by positivity)
            dsimp only [w]
            calc
              (2 * Real.sqrt (a * R) * Real.sin (θ / 2)) ^ 2
                  = 4 * (Real.sqrt (a * R) ^ 2) * Real.sin (θ / 2) ^ 2 := by ring
              _ = 2 * a * R * (2 * Real.sin (θ / 2) ^ 2) := by rw [hsq]; ring
              _ = 2 * a * R * (1 - Real.cos θ) := by rw [hcos_eq]
              _ ≤ (R - a) ^ 2 + 2 * a * R * (1 - Real.cos θ) :=
                    le_add_of_nonneg_left (sq_nonneg _)
              _ = R ^ 2 + a ^ 2 - 2 * a * R * Real.cos θ := by ring
          have hden_pos : 0 < 2 * Real.sqrt (a * R) * Real.sin (θ / 2) := by positivity
          have hsqrt_ge : 2 * Real.sqrt (a * R) * Real.sin (θ / 2) ≤ Real.sqrt (w θ) := by
            rw [← Real.sqrt_sq hden_pos.le]
            exact Real.sqrt_le_sqrt hw_ge
          have hw_pos : 0 < Real.sqrt (w θ) := hden_pos.trans_le hsqrt_ge
          have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
          have hdiv_le : h θ ≤ 1 / Real.sqrt (a * R) := by
            dsimp only [h]
            rw [div_le_div_iff₀ hw_pos (by positivity)]
            calc
              Real.sin θ * Real.sqrt (a * R)
                  = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) * Real.sqrt (a * R) := by rw [hsin_eq]
              _ ≤ 2 * Real.sin (θ / 2) * 1 * Real.sqrt (a * R) := by gcongr
              _ = 1 * (2 * Real.sqrt (a * R) * Real.sin (θ / 2)) := by ring
              _ ≤ 1 * Real.sqrt (w θ) := by gcongr
          rw [Real.norm_of_nonneg (div_nonneg hsin_pos.le hw_pos.le)]
          exact hdiv_le
    have hmeas : AEStronglyMeasurable h (volume.restrict (Set.Ioc 0 Real.pi)) :=
      (by fun_prop : Measurable h).aestronglyMeasurable
    have hconst_int : IntegrableOn (fun _ : ℝ => (1 / Real.sqrt (a * R))) (Set.Ioc 0 Real.pi) :=
      integrableOn_const (by simp)
    have hint : IntegrableOn h (Set.Ioc 0 Real.pi) := by
      refine hconst_int.mono' hmeas ?_
      refine (ae_restrict_mem measurableSet_Ioc).mono (fun θ hθ => ?_)
      exact hbound θ (Set.Ioc_subset_Icc_self hθ)
    have hint_ivl : IntervalIntegrable h volume 0 Real.pi :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr hint
    let F : ℝ → ℝ := fun θ => Real.sqrt (w θ) / (a * R)
    have hw_pos_Ioo : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, 0 < w θ := by
      intro θ hθ
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hcos_lt : Real.cos θ < 1 := by
        have hsq : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
        nlinarith [sq_pos_of_ne_zero hsin_pos.ne']
      have haR : 0 < 2 * a * R := by positivity
      dsimp only [w]
      nlinarith [sq_nonneg (R - a)]
    have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt F (h θ) θ := by
      intro θ hθ
      have hw_pos : 0 < w θ := hw_pos_Ioo θ hθ
      have hw_deriv : HasDerivAt w (2 * a * R * Real.sin θ) θ := by
        have h1 := (hasDerivAt_const θ (R ^ 2 + a ^ 2)).fun_sub
          ((Real.hasDerivAt_cos θ).const_mul (2 * a * R))
        exact h1.congr_deriv (by ring)
      have hF_deriv := (hw_deriv.sqrt hw_pos.ne').div_const (a * R)
      refine hF_deriv.congr_deriv ?_
      have hw_sqrt_ne : Real.sqrt (w θ) ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
      dsimp only [h]
      field_simp [ha_pos.ne', hR.ne']
    have hF_cont : Continuous F := by fun_prop
    have hval : ∫ θ in (0 : ℝ)..Real.pi, h θ = ((R + a) - |R - a|) / (a * R) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto Real.pi_pos hderiv hint_ivl
        hF_cont.continuousAt.continuousWithinAt hF_cont.continuousAt.continuousWithinAt]
      have hw0 : w 0 = (R - a) ^ 2 := by dsimp only [w]; simp; ring
      have hwpi : w Real.pi = (R + a) ^ 2 := by dsimp only [w]; simp; ring
      have hF0 : Real.sqrt (w 0) = |R - a| := by rw [hw0, Real.sqrt_sq_eq_abs]
      have hFpi : Real.sqrt (w Real.pi) = R + a := by rw [hwpi, Real.sqrt_sq (by linarith)]
      dsimp only [F]
      rw [hF0, hFpi]
      ring
    rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint hIoc_nonneg,
      ← intervalIntegral.integral_of_le Real.pi_pos.le, hval]

/-! ### Steps 2–4: Nonnegative Radial Profile Evaluation via `lintegral` -/

private noncomputable def shellKernel (R a : ℝ) : ℝ :=
  if a = 0 then R else min (R ^ 2 / a) R

private lemma shellKernel_nonneg {R a : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) :
    0 ≤ shellKernel R a := by
  dsimp only [shellKernel]
  split_ifs with h
  · exact hR
  · exact le_min (div_nonneg (sq_nonneg R) ha) hR

private lemma continuousOn_shellKernel {R₁ R₂ a : ℝ} :
    ContinuousOn (fun R => shellKernel R a) (Set.Icc R₁ R₂) := by
  dsimp only [shellKernel]
  split_ifs <;> fun_prop

private lemma two_pi_sq_mul_theta_eq {R a : ℝ} (hR : 0 < R) (ha : 0 ≤ a) :
    2 * Real.pi * R ^ 2 * (if a = 0 then 2 / R else ((R + a) - |R - a|) / (a * R)) =
      4 * Real.pi * shellKernel R a := by
  dsimp only [shellKernel]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [ite_true]
    field_simp [hR.ne']
    ring
  · rw [ite_eq_right ha_pos.ne', ite_eq_right ha_pos.ne']
    by_cases hRa : a ≤ R
    · have habs : |R - a| = R - a := abs_of_nonneg (by linarith)
      have hmin : min (R ^ 2 / a) R = R := by
        refine min_eq_right ?_
        rw [le_div_iff₀ ha_pos]
        nlinarith
      rw [habs, hmin]
      field_simp [ha_pos.ne', hR.ne']
      ring
    · have haR : R ≤ a := (not_le.mp hRa).le
      have habs : |R - a| = a - R := by
        rw [abs_of_neg (by linarith)]
        ring
      have hmin : min (R ^ 2 / a) R = R ^ 2 / a := by
        refine min_eq_left ?_
        rw [div_le_iff₀ ha_pos]
        nlinarith
      rw [habs, hmin]
      field_simp [ha_pos.ne', hR.ne']
      ring

private lemma measurable_shellIndicator {R₁ R₂ : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc R₁ R₂)) :
    Measurable ((Set.Icc R₁ R₂).indicator g) := by
  classical
  have heq : (Set.Icc R₁ R₂).indicator g = fun r => if r ∈ Set.Icc R₁ R₂ then g r else 0 :=
    funext fun r => Set.indicator_apply (Set.Icc R₁ R₂) g r
  rw [heq]
  exact hg.measurable_piecewise continuous_zero.continuousOn measurableSet_Icc

private lemma icc_inter_Ioi_ae_eq_Ioc {R₁ R₂ : ℝ} (h0 : 0 ≤ R₁) :
    (Set.Icc R₁ R₂ ∩ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.Ioc R₁ R₂ := by
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · have hset : (Set.Icc (0 : ℝ) R₂ ∩ Set.Ioi (0 : ℝ) : Set ℝ) = Set.Ioc 0 R₂ := by
      ext x
      exact ⟨fun ⟨hx1, hx2⟩ => ⟨hx2, hx1.2⟩, fun ⟨hx1, hx2⟩ => ⟨⟨hx1.le, hx2⟩, hx1⟩⟩
    rw [hset]
  · have hset : (Set.Icc R₁ R₂ ∩ Set.Ioi (0 : ℝ) : Set ℝ) = Set.Icc R₁ R₂ := by
      ext x
      exact ⟨fun h => h.1, fun h => ⟨h, hpos.trans_le h.1⟩⟩
    rw [hset]
    exact Ioc_ae_eq_Icc.symm

private noncomputable def cylIntegrand (a : ℝ) (g₀ : ℝ → ℝ) (ζ : ℝ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (g₀ (Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + ζ ^ 2)) /
    Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (ζ - a) ^ 2))

private lemma measurable_cylIntegrand (a : ℝ) {g₀ : ℝ → ℝ} (hg₀ : Measurable g₀) :
    Measurable (Function.uncurry (cylIntegrand a g₀)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  refine Measurable.div ?_ (by fun_prop)
  exact hg₀.comp (by fun_prop)

private lemma cylIntegrand_polar_phi (a : ℝ) (g₀ : ℝ → ℝ) (ζ ρ φ : ℝ) :
    cylIntegrand a g₀ ζ (ρ * Real.cos φ, ρ * Real.sin φ) = cylIntegrand a g₀ ζ (ρ, 0) := by
  have hsq : (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 = ρ ^ 2 + 0 ^ 2 := by
    calc
      (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2
          = ρ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = ρ ^ 2 + 0 ^ 2 := by
            rw [Real.cos_sq_add_sin_sq]
            ring
  dsimp only [cylIntegrand]
  rw [hsq]

private lemma lintegral_shell_eq_cyl {R₁ R₂ : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc R₁ R₂)) (P : EuclideanSpace ℝ (Fin 3)) :
    (∫⁻ v in shellEuc R₁ R₂, ENNReal.ofReal (g ‖v‖ / ‖v - P‖)) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ ζ : ℝ,
          ENNReal.ofReal ρ * cylIntegrand ‖P‖ ((Set.Icc R₁ R₂).indicator g) ζ (ρ, 0) := by
  let a : ℝ := ‖P‖
  let g₀ : ℝ → ℝ := (Set.Icc R₁ R₂).indicator g
  have hg₀_meas : Measurable g₀ := measurable_shellIndicator hg_cont
  have hF_meas : Measurable (Function.uncurry (cylIntegrand a g₀)) :=
    measurable_cylIntegrand a hg₀_meas
  have hrot : (∫⁻ v in shellEuc R₁ R₂, ENNReal.ofReal (g ‖v‖ / ‖v - P‖)) =
      ∫⁻ v in shellEuc R₁ R₂, ENNReal.ofReal (g₀ ‖v‖ / ‖v - a • e₂‖) := by
    rw [lintegral_shell_rotate R₁ R₂ g P]
    refine setLIntegral_congr_fun (measurableSet_shellEuc R₁ R₂) (fun v hv => ?_)
    have hv_mem : ‖v‖ ∈ Set.Icc R₁ R₂ := hv
    dsimp only [a, g₀]
    rw [Set.indicator_of_mem hv_mem]
  let S_slice : Set (ℝ × (ℝ × ℝ)) := eucToSlice.symm ⁻¹' shellEuc R₁ R₂
  have hS_meas : MeasurableSet S_slice :=
    (measurableSet_shellEuc R₁ R₂).preimage eucToSlice.symm.measurable
  have hcongr : ∀ p : ℝ × (ℝ × ℝ),
      ENNReal.ofReal (g₀ ‖eucToSlice.symm p‖ / ‖eucToSlice.symm p - a • e₂‖) =
        cylIntegrand a g₀ p.1 p.2 := by
    rintro ⟨ζ, ξ, η⟩
    rcases eucToSlice_symm_coords ζ ξ η with ⟨h0', h1', h2'⟩
    rcases e₂_coords with ⟨he0, he1, he2⟩
    have hn : ‖eucToSlice.symm (ζ, ξ, η)‖ = Real.sqrt (ξ ^ 2 + η ^ 2 + ζ ^ 2) := by
      rw [norm_euc, h0', h1', h2']
    have hd : ‖eucToSlice.symm (ζ, ξ, η) - a • e₂‖ =
        Real.sqrt (ξ ^ 2 + η ^ 2 + (ζ - a) ^ 2) := by
      rw [norm_sub_euc]
      simp [h0', h1', h2', he0, he1, he2]
    dsimp only [cylIntegrand]
    rw [hn, hd]
  have hslice_eq : (∫⁻ v in shellEuc R₁ R₂, ENNReal.ofReal (g₀ ‖v‖ / ‖v - a • e₂‖)) =
      ∫⁻ p : ℝ × (ℝ × ℝ), cylIntegrand a g₀ p.1 p.2 := by
    calc
      (∫⁻ v in shellEuc R₁ R₂, ENNReal.ofReal (g₀ ‖v‖ / ‖v - a • e₂‖))
          = ∫⁻ p in S_slice, cylIntegrand a g₀ p.1 p.2 := by
            rw [← mp_eucToSlice.symm.setLIntegral_comp_preimage_emb
              eucToSlice.symm.measurableEmbedding _ (shellEuc R₁ R₂)]
            exact setLIntegral_congr_fun hS_meas (fun p _ => hcongr p)
      _ = ∫⁻ p : ℝ × (ℝ × ℝ), S_slice.indicator (Function.uncurry (cylIntegrand a g₀)) p :=
            (lintegral_indicator hS_meas _).symm
      _ = ∫⁻ p : ℝ × (ℝ × ℝ), cylIntegrand a g₀ p.1 p.2 := by
            refine lintegral_congr (fun p => ?_)
            by_cases hp : p ∈ S_slice
            · rw [Set.indicator_of_mem hp]
              rfl
            · rw [Set.indicator_of_notMem hp]
              have hp_not : ‖eucToSlice.symm p‖ ∉ Set.Icc R₁ R₂ := hp
              rcases p with ⟨ζ, ξ, η⟩
              rcases eucToSlice_symm_coords ζ ξ η with ⟨h0', h1', h2'⟩
              have hn : ‖eucToSlice.symm (ζ, ξ, η)‖ = Real.sqrt (ξ ^ 2 + η ^ 2 + ζ ^ 2) := by
                rw [norm_euc, h0', h1', h2']
              rw [hn] at hp_not
              dsimp only [cylIntegrand, g₀]
              rw [Set.indicator_of_notMem hp_not, zero_div, ENNReal.ofReal_zero]
  let Iζ : ℝ × ℝ → ℝ≥0∞ := fun q => ∫⁻ ζ : ℝ, cylIntegrand a g₀ ζ q
  have hIζ_meas : Measurable Iζ := Measurable.lintegral_prod_left' hF_meas
  have hIρ_meas : Measurable fun ρ : ℝ => ENNReal.ofReal ρ * Iζ (ρ, 0) :=
    ENNReal.measurable_ofReal.mul (hIζ_meas.comp (measurable_id.prodMk measurable_const))
  calc
    (∫⁻ v in shellEuc R₁ R₂, ENNReal.ofReal (g ‖v‖ / ‖v - P‖))
        = ∫⁻ p : ℝ × (ℝ × ℝ), cylIntegrand a g₀ p.1 p.2 := hrot.trans hslice_eq
    _ = ∫⁻ q : ℝ × ℝ, Iζ q := lintegral_prod_symm' (Function.uncurry (cylIntegrand a g₀)) hF_meas
    _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • Iζ (polarCoord.symm p) :=
          (lintegral_comp_polarCoord_symm Iζ).symm
    _ = ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 * Iζ (p.1, 0) := by
          rw [polarCoord_target]
          refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p _ => ?_)
          dsimp only [Iζ, smul_eq_mul, polarCoord_symm_apply]
          congr 1
          exact lintegral_congr (fun ζ => cylIntegrand_polar_phi a g₀ ζ p.1 p.2)
    _ = ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ _φ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ρ * Iζ (ρ, 0) := by
          refine setLIntegral_prod (fun p => ENNReal.ofReal p.1 * Iζ (p.1, 0)) ?_
          exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul
            (hIζ_meas.comp (measurable_fst.prodMk measurable_const))).aemeasurable
    _ = ∫⁻ ρ in Set.Ioi (0 : ℝ),
          volume (Set.Ioo (-Real.pi) Real.pi) * (ENNReal.ofReal ρ * Iζ (ρ, 0)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi (fun ρ _ => ?_)
          rw [setLIntegral_const, mul_comm]
    _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ * Iζ (ρ, 0) := by
          rw [← lintegral_const_mul _ hIρ_meas, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
    _ = ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ ζ : ℝ, ENNReal.ofReal ρ * cylIntegrand a g₀ ζ (ρ, 0) := by
          congr 1
          refine setLIntegral_congr_fun measurableSet_Ioi (fun ρ _ => ?_)
          exact (lintegral_const_mul _ (hF_meas.comp (measurable_id.prodMk measurable_const))).symm

private noncomputable def cylSlice (a : ℝ) (g₀ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal p.2 * cylIntegrand a g₀ p.1 (p.2, 0)

private lemma measurable_cylSlice (a : ℝ) {g₀ : ℝ → ℝ} (hg₀ : Measurable g₀) :
    Measurable (cylSlice a g₀) := by
  unfold cylSlice cylIntegrand
  dsimp only
  have hnorm : Continuous fun p : ℝ × ℝ => Real.sqrt (p.2 ^ 2 + (0 : ℝ) ^ 2 + p.1 ^ 2) := by
    fun_prop
  have hdist : Continuous fun p : ℝ × ℝ => Real.sqrt (p.2 ^ 2 + (0 : ℝ) ^ 2 + (p.1 - a) ^ 2) := by
    fun_prop
  exact (ENNReal.measurable_ofReal.comp measurable_snd).mul
    (ENNReal.measurable_ofReal.comp ((hg₀.comp hnorm.measurable).div hdist.measurable))

private noncomputable def sphIntegrand (a : ℝ) (g₀ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (p.1 ^ 2 * g₀ p.1 *
    (Real.sin p.2 / Real.sqrt (p.1 ^ 2 + a ^ 2 - 2 * a * p.1 * Real.cos p.2)))

private lemma measurable_sphIntegrand (a : ℝ) {g₀ : ℝ → ℝ} (hg₀ : Measurable g₀) :
    Measurable (sphIntegrand a g₀) := by
  have hrad : Continuous fun p : ℝ × ℝ =>
      Real.sqrt (p.1 ^ 2 + a ^ 2 - 2 * a * p.1 * Real.cos p.2) :=
    (((continuous_fst.pow 2).add continuous_const).sub
      ((continuous_const.mul continuous_fst).mul (Real.continuous_cos.comp continuous_snd))).sqrt
  exact ENNReal.measurable_ofReal.comp
    (((measurable_fst.pow_const 2).mul (hg₀.comp measurable_fst)).mul
      ((Real.continuous_sin.comp continuous_snd).measurable.div hrad.measurable))

private lemma polar_sph_norm (R θ : ℝ) (hR : 0 ≤ R) :
    Real.sqrt ((R * Real.sin θ) ^ 2 + 0 ^ 2 + (R * Real.cos θ) ^ 2) = R := by
  have hsq : (R * Real.sin θ) ^ 2 + 0 ^ 2 + (R * Real.cos θ) ^ 2 = R ^ 2 := by
    calc
      (R * Real.sin θ) ^ 2 + 0 ^ 2 + (R * Real.cos θ) ^ 2
          = R ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = R ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [hsq, Real.sqrt_sq hR]

private lemma polar_sph_dist (R θ a : ℝ) :
    Real.sqrt ((R * Real.sin θ) ^ 2 + 0 ^ 2 + (R * Real.cos θ - a) ^ 2) =
      Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * R * Real.cos θ) := by
  congr 1
  calc
    (R * Real.sin θ) ^ 2 + 0 ^ 2 + (R * Real.cos θ - a) ^ 2
        = R ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) + a ^ 2 - 2 * a * R * Real.cos θ := by ring
    _ = R ^ 2 + a ^ 2 - 2 * a * R * Real.cos θ := by rw [Real.sin_sq_add_cos_sq, mul_one]

private lemma cyl_polar_pointwise (R₁ R₂ a : ℝ) (g : ℝ → ℝ)
    (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
    ENNReal.ofReal p.1 •
        ((Set.univ ×ˢ Set.Ioi (0 : ℝ)).indicator (cylSlice a ((Set.Icc R₁ R₂).indicator g)))
          (polarCoord.symm p) =
      ((Set.Icc R₁ R₂ ∩ Set.Ioi (0 : ℝ)) ×ˢ Set.Ioo 0 Real.pi).indicator
        (sphIntegrand a ((Set.Icc R₁ R₂).indicator g)) p := by
  rcases p with ⟨R, θ⟩
  rw [polarCoord_target, Set.mem_prod] at hp
  have hR_pos : 0 < R := hp.1
  have hsin_iff : 0 < R * Real.sin θ ↔ θ ∈ Set.Ioo 0 Real.pi := by
    rw [mul_pos_iff_of_pos_left hR_pos]
    exact sin_pos_iff_mem_Ioo_of_mem_Ioo hp.2
  have hnorm_eq := polar_sph_norm R θ hR_pos.le
  have hdist_eq := polar_sph_dist R θ a
  by_cases hmem : (R, θ) ∈ (Set.Icc R₁ R₂ ∩ Set.Ioi (0 : ℝ)) ×ˢ Set.Ioo 0 Real.pi
  · have hR_mem : R ∈ Set.Icc R₁ R₂ := hmem.1.1
    have hθ_mem : θ ∈ Set.Ioo 0 Real.pi := hmem.2
    have hsin_pos : 0 < R * Real.sin θ := hsin_iff.mpr hθ_mem
    have hcyl_mem : polarCoord.symm (R, θ) ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
      simp only [polarCoord_symm_apply, Set.mem_prod, Set.mem_univ, Set.mem_Ioi, true_and, hsin_pos]
    rw [Set.indicator_of_mem hcyl_mem, Set.indicator_of_mem hmem, polarCoord_symm_apply]
    dsimp only [cylSlice, cylIntegrand, sphIntegrand]
    rw [smul_eq_mul, hnorm_eq, hdist_eq, Set.indicator_of_mem hR_mem]
    have h1 : 0 ≤ R * Real.sin θ := hsin_pos.le
    rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul hR_pos.le]
    congr 1
    ring
  · rw [Set.indicator_of_notMem hmem]
    by_cases hcyl_mem : polarCoord.symm (R, θ) ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ)
    · have hθ_mem : θ ∈ Set.Ioo 0 Real.pi := by
        simp only [polarCoord_symm_apply, Set.mem_prod, Set.mem_univ, Set.mem_Ioi,
          true_and] at hcyl_mem
        exact hsin_iff.mp hcyl_mem
      have hR_not : R ∉ Set.Icc R₁ R₂ := fun hR_mem => hmem ⟨⟨hR_mem, hR_pos⟩, hθ_mem⟩
      rw [Set.indicator_of_mem hcyl_mem, polarCoord_symm_apply]
      dsimp only [cylSlice, cylIntegrand]
      rw [hnorm_eq, Set.indicator_of_notMem hR_not, zero_div, ENNReal.ofReal_zero, mul_zero,
        smul_zero]
    · rw [Set.indicator_of_notMem hcyl_mem, smul_zero]

private lemma lintegral_cyl_eq_polarTarget {R₁ R₂ a : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc R₁ R₂)) :
    (∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ ζ : ℝ,
        ENNReal.ofReal ρ * cylIntegrand a ((Set.Icc R₁ R₂).indicator g) ζ (ρ, 0)) =
      ∫⁻ p in (Set.Icc R₁ R₂ ∩ Set.Ioi (0 : ℝ)) ×ˢ Set.Ioo 0 Real.pi,
        sphIntegrand a ((Set.Icc R₁ R₂).indicator g) p := by
  have hg₀_meas : Measurable ((Set.Icc R₁ R₂).indicator g) := measurable_shellIndicator hg_cont
  have hH_meas : Measurable (cylSlice a ((Set.Icc R₁ R₂).indicator g)) :=
    measurable_cylSlice a hg₀_meas
  have hA_sub : (Set.Icc R₁ R₂ ∩ Set.Ioi (0 : ℝ)) ×ˢ Set.Ioo 0 Real.pi ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact Set.prod_mono Set.inter_subset_right
      (Set.Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl)
  calc
    (∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ ζ : ℝ,
        ENNReal.ofReal ρ * cylIntegrand a ((Set.Icc R₁ R₂).indicator g) ζ (ρ, 0))
        = ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ ζ in Set.univ,
            cylSlice a ((Set.Icc R₁ R₂).indicator g) (ζ, ρ) := by
          simp_rw [setLIntegral_univ]
          rfl
    _ = ∫⁻ p in Set.univ ×ˢ Set.Ioi (0 : ℝ), cylSlice a ((Set.Icc R₁ R₂).indicator g) p :=
          (setLIntegral_prod_symm (cylSlice a ((Set.Icc R₁ R₂).indicator g))
            hH_meas.aemeasurable).symm
    _ = ∫⁻ p : ℝ × ℝ,
          (Set.univ ×ˢ Set.Ioi (0 : ℝ)).indicator (cylSlice a ((Set.Icc R₁ R₂).indicator g)) p :=
          (lintegral_indicator (MeasurableSet.univ.prod measurableSet_Ioi)
            (cylSlice a ((Set.Icc R₁ R₂).indicator g))).symm
    _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
          ((Set.univ ×ˢ Set.Ioi (0 : ℝ)).indicator (cylSlice a ((Set.Icc R₁ R₂).indicator g)))
            (polarCoord.symm p) :=
          (lintegral_comp_polarCoord_symm
            ((Set.univ ×ˢ Set.Ioi (0 : ℝ)).indicator
              (cylSlice a ((Set.Icc R₁ R₂).indicator g)))).symm
    _ = ∫⁻ p in polarCoord.target,
          ((Set.Icc R₁ R₂ ∩ Set.Ioi (0 : ℝ)) ×ˢ Set.Ioo 0 Real.pi).indicator
            (sphIntegrand a ((Set.Icc R₁ R₂).indicator g)) p :=
          setLIntegral_congr_fun polarCoord.open_target.measurableSet
            (cyl_polar_pointwise R₁ R₂ a g)
    _ = ∫⁻ p in ((Set.Icc R₁ R₂ ∩ Set.Ioi (0 : ℝ)) ×ˢ Set.Ioo 0 Real.pi) ∩ polarCoord.target,
          sphIntegrand a ((Set.Icc R₁ R₂).indicator g) p :=
          setLIntegral_indicator
            ((measurableSet_Icc.inter measurableSet_Ioi).prod measurableSet_Ioo)
            (sphIntegrand a ((Set.Icc R₁ R₂).indicator g))
    _ = ∫⁻ p in (Set.Icc R₁ R₂ ∩ Set.Ioi (0 : ℝ)) ×ˢ Set.Ioo 0 Real.pi,
          sphIntegrand a ((Set.Icc R₁ R₂).indicator g) p := by
          rw [Set.inter_eq_left.mpr hA_sub]

private lemma lintegral_cyl_eq_spherical {R₁ R₂ a : ℝ} (h0 : 0 ≤ R₁)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc R₁ R₂)) :
    (∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ ζ : ℝ,
        ENNReal.ofReal ρ * cylIntegrand a ((Set.Icc R₁ R₂).indicator g) ζ (ρ, 0)) =
      ∫⁻ R in Set.Ioc R₁ R₂, ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (R ^ 2 * g R *
          (Real.sin θ / Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * R * Real.cos θ))) := by
  have hK_meas : Measurable (sphIntegrand a ((Set.Icc R₁ R₂).indicator g)) :=
    measurable_sphIntegrand a (measurable_shellIndicator hg_cont)
  calc
    (∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ ζ : ℝ,
        ENNReal.ofReal ρ * cylIntegrand a ((Set.Icc R₁ R₂).indicator g) ζ (ρ, 0))
        = ∫⁻ p in (Set.Icc R₁ R₂ ∩ Set.Ioi (0 : ℝ)) ×ˢ Set.Ioo 0 Real.pi,
            sphIntegrand a ((Set.Icc R₁ R₂).indicator g) p :=
          lintegral_cyl_eq_polarTarget hg_cont
    _ = ∫⁻ R in (Set.Icc R₁ R₂ ∩ Set.Ioi 0), ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
          sphIntegrand a ((Set.Icc R₁ R₂).indicator g) (R, θ) :=
          setLIntegral_prod (sphIntegrand a ((Set.Icc R₁ R₂).indicator g)) hK_meas.aemeasurable
    _ = ∫⁻ R in Set.Ioc R₁ R₂, ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
          sphIntegrand a ((Set.Icc R₁ R₂).indicator g) (R, θ) :=
          setLIntegral_congr (icc_inter_Ioi_ae_eq_Ioc h0)
    _ = ∫⁻ R in Set.Ioc R₁ R₂, ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (R ^ 2 * g R *
            (Real.sin θ / Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * R * Real.cos θ))) := by
          refine setLIntegral_congr_fun measurableSet_Ioc (fun R hR_mem => ?_)
          have hR_icc : R ∈ Set.Icc R₁ R₂ := Set.Ioc_subset_Icc_self hR_mem
          refine setLIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)
          dsimp only [sphIntegrand]
          rw [Set.indicator_of_mem hR_icc]

private lemma lintegral_spherical_eq_interval {R₁ R₂ a : ℝ} (h0 : 0 ≤ R₁) (h12 : R₁ ≤ R₂)
    (ha : 0 ≤ a) {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc R₁ R₂))
    (hg_nn : ∀ r ∈ Set.Icc R₁ R₂, 0 ≤ g r) :
    ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ R in Set.Ioc R₁ R₂, ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (R ^ 2 * g R *
            (Real.sin θ / Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * R * Real.cos θ))) =
      ENNReal.ofReal (4 * Real.pi * ∫ R in R₁..R₂, shellKernel R a * g R) := by
  let g₀ : ℝ → ℝ := (Set.Icc R₁ R₂).indicator g
  have hg₀_meas : Measurable g₀ := measurable_shellIndicator hg_cont
  have hstep1 :
      (∫⁻ R in Set.Ioc R₁ R₂, ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (R ^ 2 * g R *
            (Real.sin θ / Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * R * Real.cos θ)))) =
        ∫⁻ R in Set.Ioc R₁ R₂,
          ENNReal.ofReal (R ^ 2 * g R) *
            ENNReal.ofReal (if a = 0 then 2 / R else ((R + a) - |R - a|) / (a * R)) := by
    refine setLIntegral_congr_fun measurableSet_Ioc (fun R hR_mem => ?_)
    have hR_pos : 0 < R := h0.trans_lt hR_mem.1
    have hR_icc : R ∈ Set.Icc R₁ R₂ := Set.Ioc_subset_Icc_self hR_mem
    have hRg_nn : 0 ≤ R ^ 2 * g R := mul_nonneg (sq_nonneg R) (hg_nn R hR_icc)
    have hcongr_th : ∀ θ : ℝ,
        ENNReal.ofReal (R ^ 2 * g R *
          (Real.sin θ / Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * R * Real.cos θ))) =
        ENNReal.ofReal (R ^ 2 * g R) *
          ENNReal.ofReal (Real.sin θ / Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * R * Real.cos θ)) :=
      fun θ => ENNReal.ofReal_mul hRg_nn
    simp_rw [hcongr_th]
    rw [lintegral_const_mul _ (by fun_prop : Measurable fun θ =>
      ENNReal.ofReal (Real.sin θ / Real.sqrt (R ^ 2 + a ^ 2 - 2 * a * R * Real.cos θ))),
      lintegral_theta_Ioo hR_pos ha]
  have hkern_int : IntegrableOn (fun R => shellKernel R a * g R) (Set.Ioc R₁ R₂) :=
    ((continuousOn_shellKernel.mul hg_cont).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hkern_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc R₁ R₂)] (fun R => shellKernel R a * g R) := by
    refine (ae_restrict_mem measurableSet_Ioc).mono (fun R hR_mem => ?_)
    have hR_pos : 0 < R := h0.trans_lt hR_mem.1
    exact mul_nonneg (shellKernel_nonneg hR_pos.le ha) (hg_nn R (Set.Ioc_subset_Icc_self hR_mem))
  have hmeas_in : Measurable fun R : ℝ =>
      ENNReal.ofReal (R ^ 2 * g₀ R) *
        ENNReal.ofReal (if a = 0 then 2 / R else ((R + a) - |R - a|) / (a * R)) := by
    refine (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 2).mul hg₀_meas)).mul ?_
    refine ENNReal.measurable_ofReal.comp ?_
    split_ifs <;> fun_prop
  have hstep2 :
      ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ R in Set.Ioc R₁ R₂,
            ENNReal.ofReal (R ^ 2 * g R) *
              ENNReal.ofReal (if a = 0 then 2 / R else ((R + a) - |R - a|) / (a * R)) =
        ENNReal.ofReal (4 * Real.pi) *
          ∫⁻ R in Set.Ioc R₁ R₂, ENNReal.ofReal (shellKernel R a * g R) := by
    have hcongr_in : Set.EqOn
        (fun R => ENNReal.ofReal (R ^ 2 * g R) *
          ENNReal.ofReal (if a = 0 then 2 / R else ((R + a) - |R - a|) / (a * R)))
        (fun R => ENNReal.ofReal (R ^ 2 * g₀ R) *
          ENNReal.ofReal (if a = 0 then 2 / R else ((R + a) - |R - a|) / (a * R)))
        (Set.Ioc R₁ R₂) := by
      intro R hR_mem
      dsimp only [g₀]
      rw [Set.indicator_of_mem (Set.Ioc_subset_Icc_self hR_mem)]
    have hcongr_out : Set.EqOn
        (fun R => ENNReal.ofReal (shellKernel R a * g R))
        (fun R => ENNReal.ofReal (shellKernel R a * g₀ R))
        (Set.Ioc R₁ R₂) := by
      intro R hR_mem
      dsimp only [g₀]
      rw [Set.indicator_of_mem (Set.Ioc_subset_Icc_self hR_mem)]
    have hmeas_out : Measurable fun R : ℝ =>
        ENNReal.ofReal (shellKernel R a * g₀ R) := by
      refine ENNReal.measurable_ofReal.comp ?_
      exact (by dsimp only [shellKernel]; split_ifs <;> fun_prop :
        Measurable fun R => shellKernel R a).mul hg₀_meas
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr_in,
      ← lintegral_const_mul _ hmeas_in,
      setLIntegral_congr_fun measurableSet_Ioc hcongr_out,
      ← lintegral_const_mul _ hmeas_out]
    refine setLIntegral_congr_fun measurableSet_Ioc (fun R hR_mem => ?_)
    have hR_pos : 0 < R := h0.trans_lt hR_mem.1
    have hR_icc : R ∈ Set.Icc R₁ R₂ := Set.Ioc_subset_Icc_self hR_mem
    dsimp only [g₀]
    rw [Set.indicator_of_mem hR_icc,
      ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg R) (hg_nn R hR_icc)),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hid := two_pi_sq_mul_theta_eq hR_pos ha
    calc
      2 * Real.pi * (R ^ 2 * g R *
          (if a = 0 then 2 / R else ((R + a) - |R - a|) / (a * R)))
          = (2 * Real.pi * R ^ 2 *
              (if a = 0 then 2 / R else ((R + a) - |R - a|) / (a * R))) * g R := by ring
      _ = (4 * Real.pi * shellKernel R a) * g R := by rw [hid]
      _ = 4 * Real.pi * (shellKernel R a * g R) := by ring
  rw [hstep1, hstep2, ← ofReal_integral_eq_lintegral_ofReal hkern_int hkern_nn,
    ← intervalIntegral.integral_of_le h12, ← ENNReal.ofReal_mul (by positivity)]

private lemma lintegral_shell_nonneg {R₁ R₂ : ℝ} (h0 : 0 ≤ R₁) (h12 : R₁ ≤ R₂)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc R₁ R₂))
    (hg_nn : ∀ r ∈ Set.Icc R₁ R₂, 0 ≤ g r) (P : EuclideanSpace ℝ (Fin 3)) :
    (∫⁻ v in shellEuc R₁ R₂, ENNReal.ofReal (g ‖v‖ / ‖v - P‖)) =
      ENNReal.ofReal (4 * Real.pi * ∫ R in R₁..R₂, shellKernel R ‖P‖ * g R) := by
  rw [lintegral_shell_eq_cyl hg_cont P, lintegral_cyl_eq_spherical h0 hg_cont,
    lintegral_spherical_eq_interval h0 h12 (norm_nonneg P) hg_cont hg_nn]

/-! ### Signed Profile Integration via `f = f⁺ - f⁻` -/

private lemma integral_shell_nonneg {R₁ R₂ : ℝ} (h0 : 0 ≤ R₁) (h12 : R₁ ≤ R₂)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc R₁ R₂))
    (hg_nn : ∀ r ∈ Set.Icc R₁ R₂, 0 ≤ g r) (P : EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => g ‖v‖ / ‖v - P‖) (shellEuc R₁ R₂) ∧
      ∫ v in shellEuc R₁ R₂, g ‖v‖ / ‖v - P‖ =
        4 * Real.pi * ∫ R in R₁..R₂, shellKernel R ‖P‖ * g R := by
  let g₀ : ℝ → ℝ := (Set.Icc R₁ R₂).indicator g
  have hg₀_meas : Measurable g₀ := measurable_shellIndicator hg_cont
  have hmeas0 : AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin 3) => g₀ ‖v‖ / ‖v - P‖)
      (volume.restrict (shellEuc R₁ R₂)) :=
    ((hg₀_meas.comp continuous_norm.measurable).div (by fun_prop)).aestronglyMeasurable
  have hnn0 : 0 ≤ᵐ[volume.restrict (shellEuc R₁ R₂)]
      (fun v : EuclideanSpace ℝ (Fin 3) => g₀ ‖v‖ / ‖v - P‖) := by
    refine (ae_restrict_mem (measurableSet_shellEuc R₁ R₂)).mono (fun v hv => ?_)
    have hv_mem : ‖v‖ ∈ Set.Icc R₁ R₂ := hv
    simp only [g₀, Set.indicator_of_mem hv_mem]
    exact div_nonneg (hg_nn ‖v‖ hv_mem) (norm_nonneg _)
  have hcongr : Set.EqOn
      (fun v : EuclideanSpace ℝ (Fin 3) => g₀ ‖v‖ / ‖v - P‖)
      (fun v : EuclideanSpace ℝ (Fin 3) => g ‖v‖ / ‖v - P‖)
      (shellEuc R₁ R₂) := by
    intro v hv
    have hv_mem : ‖v‖ ∈ Set.Icc R₁ R₂ := hv
    dsimp only [g₀]
    rw [Set.indicator_of_mem hv_mem]
  have hlint0 :
      (∫⁻ v in shellEuc R₁ R₂, ENNReal.ofReal (g₀ ‖v‖ / ‖v - P‖)) =
        ENNReal.ofReal (4 * Real.pi * ∫ R in R₁..R₂, shellKernel R ‖P‖ * g R) := by
    rw [setLIntegral_congr_fun (measurableSet_shellEuc R₁ R₂)
      (fun v hv => congrArg ENNReal.ofReal (hcongr hv))]
    exact lintegral_shell_nonneg h0 h12 hg_cont hg_nn P
  have hint0 : IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => g₀ ‖v‖ / ‖v - P‖)
      (shellEuc R₁ R₂) := by
    refine (lintegral_ofReal_ne_top_iff_integrable hmeas0 hnn0).mp ?_
    rw [hlint0]
    exact ENNReal.ofReal_ne_top
  have hint : IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => g ‖v‖ / ‖v - P‖)
      (shellEuc R₁ R₂) :=
    hint0.congr_fun hcongr (measurableSet_shellEuc R₁ R₂)
  have hrhs_nn : 0 ≤ 4 * Real.pi * ∫ R in R₁..R₂, shellKernel R ‖P‖ * g R := by
    refine mul_nonneg (by positivity) ?_
    refine intervalIntegral.integral_nonneg h12 (fun R hR_icc => ?_)
    exact mul_nonneg (shellKernel_nonneg (h0.trans hR_icc.1) (norm_nonneg P)) (hg_nn R hR_icc)
  have heval : ∫ v in shellEuc R₁ R₂, g ‖v‖ / ‖v - P‖ =
      4 * Real.pi * ∫ R in R₁..R₂, shellKernel R ‖P‖ * g R := by
    rw [← setIntegral_congr_fun (measurableSet_shellEuc R₁ R₂) hcongr,
      integral_eq_lintegral_of_nonneg_ae hnn0 hmeas0, hlint0, ENNReal.toReal_ofReal hrhs_nn]
  exact ⟨hint, heval⟩

private lemma integral_shell_general {R₁ R₂ : ℝ} (h0 : 0 ≤ R₁) (h12 : R₁ ≤ R₂)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc R₁ R₂)) (P : EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => f ‖v‖ / ‖v - P‖) (shellEuc R₁ R₂) ∧
      ∫ v in shellEuc R₁ R₂, f ‖v‖ / ‖v - P‖ =
        4 * Real.pi * ∫ R in R₁..R₂, shellKernel R ‖P‖ * f R := by
  let fpos : ℝ → ℝ := fun r => max (f r) 0
  let fneg : ℝ → ℝ := fun r => max (-f r) 0
  have hfpos_cont : ContinuousOn fpos (Set.Icc R₁ R₂) :=
    (by fun_prop : Continuous fun x : ℝ => max x 0).continuousOn.comp hf (Set.mapsTo_univ _ _)
  have hfneg_cont : ContinuousOn fneg (Set.Icc R₁ R₂) :=
    (by fun_prop : Continuous fun x : ℝ => max x 0).continuousOn.comp hf.neg (Set.mapsTo_univ _ _)
  have hfpos_nn : ∀ r ∈ Set.Icc R₁ R₂, 0 ≤ fpos r := fun r _ => le_max_right _ _
  have hfneg_nn : ∀ r ∈ Set.Icc R₁ R₂, 0 ≤ fneg r := fun r _ => le_max_right _ _
  have hpos := integral_shell_nonneg h0 h12 hfpos_cont hfpos_nn P
  have hneg := integral_shell_nonneg h0 h12 hfneg_cont hfneg_nn P
  have hf_decomp : ∀ r : ℝ, f r = fpos r - fneg r := by
    intro r
    dsimp only [fpos, fneg]
    rcases le_total (f r) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  have hfun_eq : Set.EqOn
      (fun v : EuclideanSpace ℝ (Fin 3) => f ‖v‖ / ‖v - P‖)
      (fun v : EuclideanSpace ℝ (Fin 3) => fpos ‖v‖ / ‖v - P‖ - fneg ‖v‖ / ‖v - P‖)
      (shellEuc R₁ R₂) := by
    intro v _
    dsimp only
    rw [hf_decomp ‖v‖, sub_div]
  have hint : IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => f ‖v‖ / ‖v - P‖)
      (shellEuc R₁ R₂) :=
    (hpos.1.sub hneg.1).congr_fun hfun_eq.symm (measurableSet_shellEuc R₁ R₂)
  have hpos_ivl : IntervalIntegrable (fun R => shellKernel R ‖P‖ * fpos R) volume R₁ R₂ :=
    (continuousOn_shellKernel.mul hfpos_cont).intervalIntegrable_of_Icc h12
  have hneg_ivl : IntervalIntegrable (fun R => shellKernel R ‖P‖ * fneg R) volume R₁ R₂ :=
    (continuousOn_shellKernel.mul hfneg_cont).intervalIntegrable_of_Icc h12
  have heval : ∫ v in shellEuc R₁ R₂, f ‖v‖ / ‖v - P‖ =
      4 * Real.pi * ∫ R in R₁..R₂, shellKernel R ‖P‖ * f R := by
    rw [setIntegral_congr_fun (measurableSet_shellEuc R₁ R₂) hfun_eq,
      integral_sub hpos.1 hneg.1, hpos.2, hneg.2, ← mul_sub,
      ← intervalIntegral.integral_sub hpos_ivl hneg_ivl]
    congr 1
    refine intervalIntegral.integral_congr (fun R _ => ?_)
    rw [hf_decomp R, mul_sub]
  exact ⟨hint, heval⟩

end Problem4156

/-! ### Public Theorems (Euclidean Space Form) -/

/-- Integrability of the radial gravitational kernel `f ‖v‖ / ‖v - P‖` on the closed shell
`R₁ ≤ ‖v‖ ≤ R₂` (`0 ≤ R₁ ≤ R₂`) whenever `f` is continuous on `[R₁, R₂]`. -/
public theorem integrableOn_gravitationalPotential_shell_euclidean
    {R₁ R₂ : ℝ} (h0 : 0 ≤ R₁) (h12 : R₁ ≤ R₂) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc R₁ R₂)) (P : EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 3) => f ‖v‖ / ‖v - P‖)
      {v : EuclideanSpace ℝ (Fin 3) | R₁ ≤ ‖v‖ ∧ ‖v‖ ≤ R₂} :=
  (Problem4156.integral_shell_general h0 h12 hf P).1

/-- Demidovich Problem 4156 (Euclidean unified form for `0 < ‖P‖`):
`∫ v in {R₁ ≤ ‖v‖ ≤ R₂}, f ‖v‖ / ‖v - P‖ = 4 * π * ∫ R in R₁..R₂, min (R ^ 2 / ‖P‖) R * f R`. -/
public theorem gravitationalPotential_shell_euclidean
    {R₁ R₂ : ℝ} (h0 : 0 ≤ R₁) (h12 : R₁ ≤ R₂) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc R₁ R₂)) {P : EuclideanSpace ℝ (Fin 3)} (ha : 0 < ‖P‖) :
    ∫ v in {v : EuclideanSpace ℝ (Fin 3) | R₁ ≤ ‖v‖ ∧ ‖v‖ ≤ R₂}, f ‖v‖ / ‖v - P‖ =
      4 * Real.pi * ∫ R in R₁..R₂, min (R ^ 2 / ‖P‖) R * f R := by
  change ∫ v in Problem4156.shellEuc R₁ R₂, _ = _
  rw [(Problem4156.integral_shell_general h0 h12 hf P).2]
  congr 1
  refine intervalIntegral.integral_congr (fun R _ => ?_)
  dsimp only [Problem4156.shellKernel]
  rw [ite_eq_right ha.ne']

/-- Demidovich Problem 4156 (Euclidean inner cavity `‖P‖ ≤ R₁`, including `‖P‖ = 0`):
`∫ v in {R₁ ≤ ‖v‖ ≤ R₂}, f ‖v‖ / ‖v - P‖ = 4 * π * ∫ R in R₁..R₂, R * f R`. -/
public theorem gravitationalPotential_shell_inner_euclidean
    {R₁ R₂ : ℝ} (h0 : 0 ≤ R₁) (h12 : R₁ ≤ R₂) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc R₁ R₂)) {P : EuclideanSpace ℝ (Fin 3)} (ha : ‖P‖ ≤ R₁) :
    ∫ v in {v : EuclideanSpace ℝ (Fin 3) | R₁ ≤ ‖v‖ ∧ ‖v‖ ≤ R₂}, f ‖v‖ / ‖v - P‖ =
      4 * Real.pi * ∫ R in R₁..R₂, R * f R := by
  change ∫ v in Problem4156.shellEuc R₁ R₂, _ = _
  rw [(Problem4156.integral_shell_general h0 h12 hf P).2]
  congr 1
  refine intervalIntegral.integral_congr (fun R hR_uIcc => ?_)
  rw [Set.uIcc_of_le h12] at hR_uIcc
  dsimp only [Problem4156.shellKernel]
  by_cases ha0 : ‖P‖ = 0
  · rw [ite_eq_left ha0]
  · have ha_pos : 0 < ‖P‖ := lt_of_le_of_ne (norm_nonneg P) (Ne.symm ha0)
    have hmin : min (R ^ 2 / ‖P‖) R = R := by
      refine min_eq_right ?_
      rw [le_div_iff₀ ha_pos]
      have haR : ‖P‖ ≤ R := ha.trans hR_uIcc.1
      nlinarith [h0.trans hR_uIcc.1]
    rw [ite_eq_right ha0, hmin]

/-- Demidovich Problem 4156 (Euclidean inside the shell, `R₁ ≤ ‖P‖ ≤ R₂` and `0 < ‖P‖`):
`∫ v in {R₁ ≤ ‖v‖ ≤ R₂}, f ‖v‖ / ‖v - P‖ =`
`(4 * π / ‖P‖) * (∫ R in R₁..‖P‖, R ^ 2 * f R) + 4 * π * ∫ R in ‖P‖..R₂, R * f R`. -/
public theorem gravitationalPotential_shell_middle_euclidean
    {R₁ R₂ : ℝ} (h0 : 0 ≤ R₁) (h12 : R₁ ≤ R₂) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc R₁ R₂)) {P : EuclideanSpace ℝ (Fin 3)}
    (ha1 : R₁ ≤ ‖P‖) (ha2 : ‖P‖ ≤ R₂) (ha_pos : 0 < ‖P‖) :
    ∫ v in {v : EuclideanSpace ℝ (Fin 3) | R₁ ≤ ‖v‖ ∧ ‖v‖ ≤ R₂}, f ‖v‖ / ‖v - P‖ =
      (4 * Real.pi / ‖P‖) * (∫ R in R₁..‖P‖, R ^ 2 * f R) +
        4 * Real.pi * ∫ R in ‖P‖..R₂, R * f R := by
  rw [gravitationalPotential_shell_euclidean h0 h12 hf ha_pos]
  have hcont_min : ContinuousOn (fun R => min (R ^ 2 / ‖P‖) R * f R) (Set.Icc R₁ R₂) := by
    refine ((Continuous.min (by fun_prop) continuous_id).continuousOn).mul hf
  have hI1 : IntervalIntegrable (fun R => min (R ^ 2 / ‖P‖) R * f R) volume R₁ ‖P‖ :=
    (hcont_min.mono (Set.Icc_subset_Icc_right ha2)).intervalIntegrable_of_Icc ha1
  have hI2 : IntervalIntegrable (fun R => min (R ^ 2 / ‖P‖) R * f R) volume ‖P‖ R₂ :=
    (hcont_min.mono (Set.Icc_subset_Icc_left ha1)).intervalIntegrable_of_Icc ha2
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, mul_add]
  have hleft :
      (∫ R in R₁..‖P‖, min (R ^ 2 / ‖P‖) R * f R) =
        (∫ R in R₁..‖P‖, R ^ 2 * f R) / ‖P‖ := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr (fun R hR_uIcc => ?_)
    rw [Set.uIcc_of_le ha1] at hR_uIcc
    have hR_nn : 0 ≤ R := h0.trans hR_uIcc.1
    have hmin : min (R ^ 2 / ‖P‖) R = R ^ 2 / ‖P‖ := by
      refine min_eq_left ?_
      rw [div_le_iff₀ ha_pos]
      nlinarith [hR_uIcc.2]
    rw [hmin]
    ring
  have hright :
      (∫ R in ‖P‖..R₂, min (R ^ 2 / ‖P‖) R * f R) = ∫ R in ‖P‖..R₂, R * f R := by
    refine intervalIntegral.integral_congr (fun R hR_uIcc => ?_)
    rw [Set.uIcc_of_le ha2] at hR_uIcc
    have hmin : min (R ^ 2 / ‖P‖) R = R := by
      refine min_eq_right ?_
      rw [le_div_iff₀ ha_pos]
      nlinarith [hR_uIcc.1, h0.trans (ha1.trans hR_uIcc.1)]
    rw [hmin]
  rw [hleft, hright]
  ring

/-- Demidovich Problem 4156 (Euclidean outside shell, `R₂ ≤ ‖P‖` and `0 < ‖P‖`):
`∫ v in {R₁ ≤ ‖v‖ ≤ R₂}, f ‖v‖ / ‖v - P‖ = (4 * π / ‖P‖) * ∫ R in R₁..R₂, R ^ 2 * f R`. -/
public theorem gravitationalPotential_shell_outer_euclidean
    {R₁ R₂ : ℝ} (h0 : 0 ≤ R₁) (h12 : R₁ ≤ R₂) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc R₁ R₂)) {P : EuclideanSpace ℝ (Fin 3)}
    (ha2 : R₂ ≤ ‖P‖) (ha_pos : 0 < ‖P‖) :
    ∫ v in {v : EuclideanSpace ℝ (Fin 3) | R₁ ≤ ‖v‖ ∧ ‖v‖ ≤ R₂}, f ‖v‖ / ‖v - P‖ =
      (4 * Real.pi / ‖P‖) * ∫ R in R₁..R₂, R ^ 2 * f R := by
  rw [gravitationalPotential_shell_euclidean h0 h12 hf ha_pos]
  have hcongr :
      (∫ R in R₁..R₂, min (R ^ 2 / ‖P‖) R * f R) = (∫ R in R₁..R₂, R ^ 2 * f R) / ‖P‖ := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr (fun R hR_uIcc => ?_)
    rw [Set.uIcc_of_le h12] at hR_uIcc
    have hR_nn : 0 ≤ R := h0.trans hR_uIcc.1
    have hmin : min (R ^ 2 / ‖P‖) R = R ^ 2 / ‖P‖ := by
      refine min_eq_left ?_
      rw [div_le_iff₀ ha_pos]
      nlinarith [hR_uIcc.2.trans ha2]
    rw [hmin]
    ring
  rw [hcongr]
  ring

/-! ### Public Theorems (Cartesian `ℝ × ℝ × ℝ` Form) -/

namespace Problem4156

private def shellCart (R₁ R₂ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | R₁ ^ 2 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R₂ ^ 2}

private lemma measurableSet_shellCart (R₁ R₂ : ℝ) : MeasurableSet (shellCart R₁ R₂) :=
  (isClosed_le continuous_const (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ =>
      p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)).measurableSet.inter
    (isClosed_le (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ =>
      p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) continuous_const).measurableSet

private lemma cart_preimage_shell {R₁ R₂ : ℝ} (h0 : 0 ≤ R₁) (h12 : R₁ ≤ R₂) :
    cartToEuc ⁻¹' shellEuc R₁ R₂ = shellCart R₁ R₂ := by
  ext ⟨ξ, η, ζ⟩
  rcases cartToEuc_coords ξ η ζ with ⟨hc0, hc1, hc2⟩
  simp only [Set.mem_preimage, shellEuc, shellCart, Set.mem_ofPred_eq]
  rw [← sq_le_sq₀ h0 (norm_nonneg _), ← sq_le_sq₀ (norm_nonneg _) (h0.trans h12),
    norm_sq_euc, hc0, hc1, hc2]

private lemma cart_norm (x y z : ℝ) :
    ‖cartToEuc (x, y, z)‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  rcases cartToEuc_coords x y z with ⟨hc0, hc1, hc2⟩
  rw [norm_euc, hc0, hc1, hc2]

private lemma cart_dist (x y z : ℝ) (p : ℝ × ℝ × ℝ) :
    ‖cartToEuc p - cartToEuc (x, y, z)‖ =
      Real.sqrt ((p.1 - x) ^ 2 + (p.2.1 - y) ^ 2 + (p.2.2 - z) ^ 2) := by
  rcases cartToEuc_coords p.1 p.2.1 p.2.2 with ⟨hp0, hp1, hp2⟩
  rcases cartToEuc_coords x y z with ⟨hx0, hx1, hx2⟩
  rw [norm_sub_euc, hp0, hp1, hp2, hx0, hx1, hx2]

private lemma cart_shell_integral_bridge {R₁ R₂ : ℝ} (h0 : 0 ≤ R₁) (h12 : R₁ ≤ R₂)
    (f : ℝ → ℝ) (x y z : ℝ) :
    (∫ p in shellCart R₁ R₂,
        f (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) /
          Real.sqrt ((p.1 - x) ^ 2 + (p.2.1 - y) ^ 2 + (p.2.2 - z) ^ 2)) =
      ∫ v in shellEuc R₁ R₂, f ‖v‖ / ‖v - cartToEuc (x, y, z)‖ := by
  rw [← cart_preimage_shell h0 h12]
  have hcongr : ∀ p : ℝ × ℝ × ℝ,
      f (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) /
          Real.sqrt ((p.1 - x) ^ 2 + (p.2.1 - y) ^ 2 + (p.2.2 - z) ^ 2) =
        f ‖cartToEuc p‖ / ‖cartToEuc p - cartToEuc (x, y, z)‖ := by
    intro p
    rw [cart_norm p.1 p.2.1 p.2.2, cart_dist x y z p]
  simp_rw [hcongr]
  exact mp_cartToEuc.setIntegral_preimage_emb cartToEuc.measurableEmbedding
    (fun v => f ‖v‖ / ‖v - cartToEuc (x, y, z)‖) (shellEuc R₁ R₂)

end Problem4156

/-- Integrability of the Cartesian gravitational kernel on `{R₁² ≤ ξ² + η² + ζ² ≤ R₂²}` for
any `0 ≤ R₁ ≤ R₂`, continuous radial density `f` on `[R₁, R₂]`, and point `(x, y, z)`. -/
public theorem integrableOn_gravitationalPotential_shell
    {R₁ R₂ : ℝ} (h0 : 0 ≤ R₁) (h12 : R₁ ≤ R₂) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc R₁ R₂)) (x y z : ℝ) :
    IntegrableOn
      (fun p : ℝ × ℝ × ℝ =>
        f (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) /
          Real.sqrt ((p.1 - x) ^ 2 + (p.2.1 - y) ^ 2 + (p.2.2 - z) ^ 2))
      {p : ℝ × ℝ × ℝ | R₁ ^ 2 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧
        p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R₂ ^ 2} := by
  have heuc := integrableOn_gravitationalPotential_shell_euclidean h0 h12 hf
    (Problem4156.cartToEuc (x, y, z))
  have hcomp := (Problem4156.mp_cartToEuc.integrableOn_comp_preimage
    Problem4156.cartToEuc.measurableEmbedding
    (f := fun v : EuclideanSpace ℝ (Fin 3) => f ‖v‖ / ‖v - Problem4156.cartToEuc (x, y, z)‖)
    (s := Problem4156.shellEuc R₁ R₂)).mpr heuc
  rw [Problem4156.cart_preimage_shell h0 h12] at hcomp
  refine hcomp.congr_fun (fun ⟨ξ, η, ζ⟩ _ => ?_) (Problem4156.measurableSet_shellCart R₁ R₂)
  dsimp only [Function.comp_apply]
  rw [Problem4156.cart_norm, Problem4156.cart_dist]

/-- Demidovich Problem 4156 (Cartesian unified form for `0 < √(x² + y² + z²)`):
`∭_{R₁² ≤ ξ² + η² + ζ² ≤ R₂²} f(√(ξ² + η² + ζ²)) / √((ξ - x)² + (η - y)² + (ζ - z)²) =`
`4 * π * ∫ R in R₁..R₂, min (R ^ 2 / √(x² + y² + z²)) R * f R`. -/
public theorem gravitationalPotential_shell
    {R₁ R₂ : ℝ} (h0 : 0 ≤ R₁) (h12 : R₁ ≤ R₂) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc R₁ R₂)) {x y z : ℝ}
    (ha : 0 < Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) :
    (∫ p in {p : ℝ × ℝ × ℝ | R₁ ^ 2 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧
        p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R₂ ^ 2},
      f (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) /
        Real.sqrt ((p.1 - x) ^ 2 + (p.2.1 - y) ^ 2 + (p.2.2 - z) ^ 2)) =
    4 * Real.pi * ∫ R in R₁..R₂, min (R ^ 2 / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) R * f R := by
  have ha' : 0 < ‖Problem4156.cartToEuc (x, y, z)‖ := by
    simpa [Problem4156.cart_norm] using ha
  change (∫ p in Problem4156.shellCart R₁ R₂, _) = _
  rw [Problem4156.cart_shell_integral_bridge h0 h12 f x y z]
  change (∫ v in {v : EuclideanSpace ℝ (Fin 3) | R₁ ≤ ‖v‖ ∧ ‖v‖ ≤ R₂}, _) = _
  rw [gravitationalPotential_shell_euclidean h0 h12 hf ha', Problem4156.cart_norm]

/-- Demidovich Problem 4156 (Cartesian inner cavity, `√(x² + y² + z²) ≤ R₁`, including `0`):
`∭_{R₁² ≤ ξ² + η² + ζ² ≤ R₂²} f(√(ξ² + η² + ζ²)) / √((ξ - x)² + (η - y)² + (ζ - z)²) =`
`4 * π * ∫ R in R₁..R₂, R * f R`. -/
public theorem gravitationalPotential_shell_inner
    {R₁ R₂ : ℝ} (h0 : 0 ≤ R₁) (h12 : R₁ ≤ R₂) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc R₁ R₂)) {x y z : ℝ}
    (ha : Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ≤ R₁) :
    (∫ p in {p : ℝ × ℝ × ℝ | R₁ ^ 2 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧
        p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R₂ ^ 2},
      f (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) /
        Real.sqrt ((p.1 - x) ^ 2 + (p.2.1 - y) ^ 2 + (p.2.2 - z) ^ 2)) =
    4 * Real.pi * ∫ R in R₁..R₂, R * f R := by
  have ha' : ‖Problem4156.cartToEuc (x, y, z)‖ ≤ R₁ := by
    simpa [Problem4156.cart_norm] using ha
  change (∫ p in Problem4156.shellCart R₁ R₂, _) = _
  rw [Problem4156.cart_shell_integral_bridge h0 h12 f x y z]
  change (∫ v in {v : EuclideanSpace ℝ (Fin 3) | R₁ ≤ ‖v‖ ∧ ‖v‖ ≤ R₂}, _) = _
  rw [gravitationalPotential_shell_inner_euclidean h0 h12 hf ha']

/-- Demidovich Problem 4156 (Cartesian inside the shell, `R₁ ≤ a ≤ R₂` and `0 < a`):
`∭_{R₁² ≤ ξ² + η² + ζ² ≤ R₂²} f(√(ξ² + η² + ζ²)) / √((ξ - x)² + (η - y)² + (ζ - z)²) =`
`(4 * π / a) * ∫ R in R₁..a, R ^ 2 * f R + 4 * π * ∫ R in a..R₂, R * f R`,
where `a = √(x² + y² + z²)`. -/
public theorem gravitationalPotential_shell_middle
    {R₁ R₂ : ℝ} (h0 : 0 ≤ R₁) (h12 : R₁ ≤ R₂) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc R₁ R₂)) {x y z : ℝ}
    (ha1 : R₁ ≤ Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))
    (ha2 : Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ≤ R₂)
    (ha_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) :
    (∫ p in {p : ℝ × ℝ × ℝ | R₁ ^ 2 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧
        p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R₂ ^ 2},
      f (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) /
        Real.sqrt ((p.1 - x) ^ 2 + (p.2.1 - y) ^ 2 + (p.2.2 - z) ^ 2)) =
    (4 * Real.pi / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) *
        (∫ R in R₁..(Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)), R ^ 2 * f R) +
      4 * Real.pi * ∫ R in (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))..R₂, R * f R := by
  have ha1' : R₁ ≤ ‖Problem4156.cartToEuc (x, y, z)‖ := by
    simpa [Problem4156.cart_norm] using ha1
  have ha2' : ‖Problem4156.cartToEuc (x, y, z)‖ ≤ R₂ := by
    simpa [Problem4156.cart_norm] using ha2
  have ha_pos' : 0 < ‖Problem4156.cartToEuc (x, y, z)‖ := by
    simpa [Problem4156.cart_norm] using ha_pos
  change (∫ p in Problem4156.shellCart R₁ R₂, _) = _
  rw [Problem4156.cart_shell_integral_bridge h0 h12 f x y z]
  change (∫ v in {v : EuclideanSpace ℝ (Fin 3) | R₁ ≤ ‖v‖ ∧ ‖v‖ ≤ R₂}, _) = _
  rw [gravitationalPotential_shell_middle_euclidean h0 h12 hf ha1' ha2' ha_pos',
    Problem4156.cart_norm]

/-- Demidovich Problem 4156 (Cartesian outside the shell, `R₂ ≤ a` and `0 < a`):
`∭_{R₁² ≤ ξ² + η² + ζ² ≤ R₂²} f(√(ξ² + η² + ζ²)) / √((ξ - x)² + (η - y)² + (ζ - z)²) =`
`(4 * π / a) * ∫ R in R₁..R₂, R ^ 2 * f R`, where `a = √(x² + y² + z²)`. -/
public theorem gravitationalPotential_shell_outer
    {R₁ R₂ : ℝ} (h0 : 0 ≤ R₁) (h12 : R₁ ≤ R₂) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc R₁ R₂)) {x y z : ℝ}
    (ha2 : R₂ ≤ Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))
    (ha_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) :
    (∫ p in {p : ℝ × ℝ × ℝ | R₁ ^ 2 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧
        p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R₂ ^ 2},
      f (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) /
        Real.sqrt ((p.1 - x) ^ 2 + (p.2.1 - y) ^ 2 + (p.2.2 - z) ^ 2)) =
    (4 * Real.pi / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) * ∫ R in R₁..R₂, R ^ 2 * f R := by
  have ha2' : R₂ ≤ ‖Problem4156.cartToEuc (x, y, z)‖ := by
    simpa [Problem4156.cart_norm] using ha2
  have ha_pos' : 0 < ‖Problem4156.cartToEuc (x, y, z)‖ := by
    simpa [Problem4156.cart_norm] using ha_pos
  change (∫ p in Problem4156.shellCart R₁ R₂, _) = _
  rw [Problem4156.cart_shell_integral_bridge h0 h12 f x y z]
  change (∫ v in {v : EuclideanSpace ℝ (Fin 3) | R₁ ≤ ‖v‖ ∧ ‖v‖ ≤ R₂}, _) = _
  rw [gravitationalPotential_shell_outer_euclidean h0 h12 hf ha2' ha_pos',
    Problem4156.cart_norm]
