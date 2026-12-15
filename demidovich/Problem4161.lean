/-
Problem: Demidovich Problem 4161 (PDF p. 314 / book p. 302 — Improper Double Integrals, §9)
Determine the convergence of the improper double integral
  ∬_{x² + y² ≥ 1} (φ(x, y) / (x² + y²)^p) dx dy
as a function of p ∈ ℝ, where φ : ℝ × ℝ → ℝ is continuous on Ω = {(x, y) | x² + y² ≥ 1} and
satisfies 0 < m ≤ |φ(x, y)| ≤ M on Ω.
Result: The integral converges (and is absolutely integrable) if and only if 1 < p, and diverges
for p ≤ 1.

Lean version: leanprover/lean4:v4.36.0 (Lake 5.0.0)
Mathlib revision: v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/

module

public import Mathlib

set_option linter.style.header false

/-!
# Demidovich Problem 4161 — Convergence of an Improper Double Integral

Formalization of the convergence criterion for
`∬_{x² + y² ≥ 1} φ(x, y) / (x² + y²) ^ p dx dy` (`φ` continuous on `Ω = {q | 1 ≤ q.1 ^ 2 + q.2 ^ 2}`
with `0 < m ≤ |φ q| ≤ M`):
1. Polar coordinate reduction via `lintegral_comp_polarCoord_symm` for radial comparison kernels
   `c / (x² + y²) ^ p`, mapping `dx dy = r dr dθ` so the integrand becomes `2π c · r ^ (1 - 2 p)`.
2. `IntegrableOn` iff `1 < p`:
   - `1 < p`: comparison with `M / r ^ (2 p)` gives finite `ℝ≥0∞` integral from
     `integrableOn_Ioi_rpow_of_lt` (`1 - 2 p < -1`), yielding `IntegrableOn` and monotone
     exhausting-sequence convergence (`tendsto_integral_of_dominated_convergence`).
   - `p ≤ 1`: comparison on annuli `1 ≤ x² + y² ≤ R²` with `r⁻¹ ≤ r ^ (1 - 2 p)` yields the
     lower bound `2π m · log R`, disproving `IntegrableOn`.
3. Constant sign on the connected domain `Ω`: since `Ω` is preconnected (continuous image of
   `Ici 1 ×ˢ univ` via `Complex.arg`) and `φ` never vanishes on `Ω`, `φ` has constant sign (`m ≤ φ`
   or `φ ≤ -m`) on `Ω`, giving `|∫_{annulus R} φ / r ^ (2 p)| ≥ 2π m · log R → +∞` as `R → +∞`.
4. Both primary Cartesian (`ℝ × ℝ`) theorems and `EuclideanSpace ℝ (Fin 2)` equivalents.

- Lean version: `leanprover/lean4:v4.36.0` (Lake `5.0.0`)
- Mathlib revision: `v4.36.0`
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace Problem4161

/-! ### Domain Sets, Compactness, and Integrand Continuity -/

private def omega : Set (ℝ × ℝ) :=
  {q | 1 ≤ q.1 ^ 2 + q.2 ^ 2}

private def annulus (R : ℝ) : Set (ℝ × ℝ) :=
  {q | 1 ≤ q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2}

private def radialRegion (S : Set ℝ) : Set (ℝ × ℝ) :=
  {q | Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ∈ S}

private lemma isClosed_omega : IsClosed omega :=
  isClosed_le continuous_const (by fun_prop : Continuous fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2)

private lemma measurableSet_omega : MeasurableSet omega :=
  isClosed_omega.measurableSet

private lemma isClosed_annulus (R : ℝ) : IsClosed (annulus R) :=
  isClosed_omega.inter
    (isClosed_le (by fun_prop : Continuous fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) continuous_const)

private lemma measurableSet_annulus (R : ℝ) : MeasurableSet (annulus R) :=
  (isClosed_annulus R).measurableSet

private lemma annulus_subset_omega (R : ℝ) : annulus R ⊆ omega :=
  fun _ hq => hq.1

private lemma isCompact_annulus {R : ℝ} (hR : 0 ≤ R) : IsCompact (annulus R) := by
  have hsub : annulus R ⊆ Metric.closedBall (0 : ℝ × ℝ) R := by
    intro q hq
    have hq1 : |q.1| ≤ R := by
      have hsq : q.1 ^ 2 ≤ R ^ 2 := by linarith [hq.2, sq_nonneg q.2]
      rw [← abs_of_nonneg hR]
      exact sq_le_sq.mp hsq
    have hq2 : |q.2| ≤ R := by
      have hsq : q.2 ^ 2 ≤ R ^ 2 := by linarith [hq.2, sq_nonneg q.1]
      rw [← abs_of_nonneg hR]
      exact sq_le_sq.mp hsq
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (by simpa [Real.norm_eq_abs] using hq1) (by simpa [Real.norm_eq_abs] using hq2)
  exact (isCompact_closedBall (0 : ℝ × ℝ) R).of_isClosed_subset (isClosed_annulus R) hsub

private lemma omega_eq_radialRegion : omega = radialRegion (Set.Ici (1 : ℝ)) := by
  ext q
  simp only [omega, radialRegion, Set.mem_Ici, Set.mem_ofPred_eq]
  exact Real.one_le_sqrt.symm

private lemma annulus_eq_radialRegion {R : ℝ} (hR : 0 ≤ R) :
    annulus R = radialRegion (Set.Icc (1 : ℝ) R) := by
  ext q
  simp only [annulus, radialRegion, Set.mem_Icc, Set.mem_ofPred_eq]
  have h1 : 1 ≤ q.1 ^ 2 + q.2 ^ 2 ↔ 1 ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := Real.one_le_sqrt.symm
  have h2 : q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2 ↔ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤ R := by
    constructor
    · intro hle
      calc
        Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hle
        _ = R := Real.sqrt_sq hR
    · intro hle
      have hnn : 0 ≤ q.1 ^ 2 + q.2 ^ 2 := by positivity
      calc
        q.1 ^ 2 + q.2 ^ 2 = Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ R ^ 2 := (sq_le_sq₀ (Real.sqrt_nonneg _) hR).mpr hle
  exact and_congr h1 h2

private lemma continuousOn_kernel {φ : ℝ × ℝ → ℝ} (hφ : ContinuousOn φ omega) (p : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p) omega := by
  refine hφ.div ?_ (fun q hq => ?_)
  · refine ContinuousOn.rpow_const (by fun_prop) (fun q hq => Or.inl ?_)
    have : 1 ≤ q.1 ^ 2 + q.2 ^ 2 := hq
    linarith
  · have : 0 < q.1 ^ 2 + q.2 ^ 2 := lt_of_lt_of_le zero_lt_one hq
    exact (Real.rpow_pos_of_pos this p).ne'

private lemma continuousOn_const_kernel (c p : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => c / (q.1 ^ 2 + q.2 ^ 2) ^ p) omega :=
  continuousOn_kernel continuousOn_const p

/-! ### Step 1: Polar Coordinate Comparison for Radial Kernels -/

private lemma polar_rpow_eq {r p : ℝ} (hr : 0 < r) :
    r / (r ^ 2) ^ p = r ^ (1 - 2 * p) := by
  nth_rw 1 [← Real.rpow_one r]
  rw [← Real.rpow_two r, ← Real.rpow_mul hr.le, ← Real.rpow_sub hr]

private lemma lintegral_radialRegion_const_div_rpow {S : Set ℝ} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ Set.Ici (1 : ℝ)) {c : ℝ} (hc : 0 ≤ c) (p : ℝ) :
    (∫⁻ q in radialRegion S, ENNReal.ofReal (c / (q.1 ^ 2 + q.2 ^ 2) ^ p)) =
      ENNReal.ofReal (2 * Real.pi * c) * ∫⁻ r in S, ENNReal.ofReal (r ^ (1 - 2 * p)) := by
  let F : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (c / (q.1 ^ 2 + q.2 ^ 2) ^ p)
  let B_pol : Set (ℝ × ℝ) := S ×ˢ Set.Ioo (-Real.pi) Real.pi
  let radf : ℝ → ℝ := fun r => r ^ (1 - 2 * p)
  have hradf_meas : Measurable radf := measurable_id.pow_const (1 - 2 * p)
  have hB_meas : MeasurableSet B_pol := hS_meas.prod measurableSet_Ioo
  have hB_sub : B_pol ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact Set.prod_mono (fun _ hr => lt_of_lt_of_le zero_lt_one (hS_sub hr)) Set.Subset.rfl
  have hR_meas : MeasurableSet (radialRegion S) :=
    hS_meas.preimage
      (by fun_prop : Continuous fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)).measurable
  have hpol : (∫⁻ q in radialRegion S, F q) =
      ∫⁻ q_pol in B_pol, ENNReal.ofReal c * ENNReal.ofReal (radf q_pol.1) := by
    rw [← lintegral_indicator hR_meas F, ← lintegral_comp_polarCoord_symm]
    calc
      (∫⁻ q_pol in polarCoord.target,
          ENNReal.ofReal q_pol.1 • (radialRegion S).indicator F (polarCoord.symm q_pol))
          = ∫⁻ q_pol in polarCoord.target,
              B_pol.indicator (fun q_pol => ENNReal.ofReal c * ENNReal.ofReal (radf q_pol.1))
                q_pol := by
            refine setLIntegral_congr_fun polarCoord.open_target.measurableSet ?_
            rintro ⟨r, θ⟩ hrt
            rw [polarCoord_target, Set.mem_prod] at hrt
            have hr_pos : 0 < r := hrt.1
            have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
              calc
                (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
                    r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
                _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
            have hmem_iff : polarCoord.symm (r, θ) ∈ radialRegion S ↔ (r, θ) ∈ B_pol := by
              simp only [radialRegion, B_pol, polarCoord_symm_apply, Set.mem_ofPred_eq,
                Set.mem_prod, hsq, Real.sqrt_sq hr_pos.le, hrt.2, and_true]
            dsimp only
            by_cases hmem : (r, θ) ∈ B_pol
            · have hmemR : polarCoord.symm (r, θ) ∈ radialRegion S := hmem_iff.mpr hmem
              rw [Set.indicator_of_mem hmemR, Set.indicator_of_mem hmem, smul_eq_mul]
              dsimp only [F, radf]
              rw [polarCoord_symm_apply]
              dsimp only
              rw [hsq, ← ENNReal.ofReal_mul hr_pos.le, ← ENNReal.ofReal_mul hc]
              congr 1
              rw [← polar_rpow_eq hr_pos]
              ring
            · have hnotR : polarCoord.symm (r, θ) ∉ radialRegion S :=
                fun hm => hmem (hmem_iff.mp hm)
              rw [Set.indicator_of_notMem hnotR, Set.indicator_of_notMem hmem, smul_zero]
      _ = ∫⁻ q_pol in B_pol ∩ polarCoord.target,
            ENNReal.ofReal c * ENNReal.ofReal (radf q_pol.1) := setLIntegral_indicator hB_meas _
      _ = ∫⁻ q_pol in B_pol, ENNReal.ofReal c * ENNReal.ofReal (radf q_pol.1) := by
            rw [Set.inter_eq_left.mpr hB_sub]
  have hprod_meas : Measurable fun q_pol : ℝ × ℝ =>
      B_pol.indicator (fun q_pol => ENNReal.ofReal c * ENNReal.ofReal (radf q_pol.1)) q_pol :=
    (measurable_const.mul (ENNReal.measurable_ofReal.comp
      (hradf_meas.comp measurable_fst))).indicator hB_meas
  calc
    (∫⁻ q in radialRegion S, F q)
        = ∫⁻ q_pol in B_pol, ENNReal.ofReal c * ENNReal.ofReal (radf q_pol.1) := hpol
    _ = ∫⁻ q_pol,
          B_pol.indicator (fun q_pol => ENNReal.ofReal c * ENNReal.ofReal (radf q_pol.1)) q_pol :=
          (lintegral_indicator hB_meas _).symm
    _ = ∫⁻ r, ∫⁻ _θ,
          B_pol.indicator (fun q_pol => ENNReal.ofReal c * ENNReal.ofReal (radf q_pol.1)) (r, _θ) :=
          lintegral_prod _ hprod_meas.aemeasurable
    _ = ∫⁻ r, S.indicator
          (fun r => ENNReal.ofReal (2 * Real.pi * c) * ENNReal.ofReal (radf r)) r := by
          refine lintegral_congr (fun r => ?_)
          by_cases hr : r ∈ S
          · rw [Set.indicator_of_mem hr]
            have hcongr : (fun θ : ℝ =>
                B_pol.indicator
                  (fun q_pol => ENNReal.ofReal c * ENNReal.ofReal (radf q_pol.1)) (r, θ)) =
                (Set.Ioo (-Real.pi) Real.pi).indicator
                  (fun _ => ENNReal.ofReal c * ENNReal.ofReal (radf r)) := by
              ext θ
              by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
              · rw [Set.indicator_of_mem (show (r, θ) ∈ B_pol from ⟨hr, hθ⟩),
                  Set.indicator_of_mem hθ]
              · rw [Set.indicator_of_notMem (fun hm : (r, θ) ∈ B_pol => hθ hm.2),
                  Set.indicator_of_notMem hθ]
            rw [hcongr, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
              sub_neg_eq_add, ← two_mul, mul_comm _ (ENNReal.ofReal (2 * Real.pi)), ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity)]
          · rw [Set.indicator_of_notMem hr]
            have hzero : (fun θ : ℝ =>
                B_pol.indicator
                  (fun q_pol => ENNReal.ofReal c * ENNReal.ofReal (radf q_pol.1)) (r, θ)) =
                fun _ => 0 := by
              ext θ
              exact Set.indicator_of_notMem (fun hm : (r, θ) ∈ B_pol => hr hm.1) _
            rw [hzero, lintegral_zero]
    _ = ENNReal.ofReal (2 * Real.pi * c) * ∫⁻ r in S, ENNReal.ofReal (radf r) := by
          rw [lintegral_indicator hS_meas,
            lintegral_const_mul' (ENNReal.ofReal (2 * Real.pi * c)) _ ENNReal.ofReal_ne_top]

/-! ### Step 2: Integrability Criterion (`1 < p` vs `p ≤ 1`) -/

private lemma integrableOn_of_one_lt {φ : ℝ × ℝ → ℝ} {M p : ℝ}
    (hφ_cont : ContinuousOn φ omega) (hφ_hi : ∀ q ∈ omega, |φ q| ≤ M) (hp : 1 < p) :
    IntegrableOn (fun q : ℝ × ℝ => φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p) omega := by
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hcont := continuousOn_kernel hφ_cont p
  refine ⟨hcont.aestronglyMeasurable measurableSet_omega, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
  have hle_majorant :
      (∫⁻ q in omega, ENNReal.ofReal ‖φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p‖) ≤
        ∫⁻ q in omega, ENNReal.ofReal (M' / (q.1 ^ 2 + q.2 ^ 2) ^ p) := by
    refine setLIntegral_mono_ae' measurableSet_omega (ae_of_all _ (fun q hq => ?_))
    refine ENNReal.ofReal_le_ofReal ?_
    have hq_pos : 0 < q.1 ^ 2 + q.2 ^ 2 := lt_of_lt_of_le zero_lt_one hq
    have hpow_pos : 0 < (q.1 ^ 2 + q.2 ^ 2) ^ p := Real.rpow_pos_of_pos hq_pos p
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpow_pos]
    exact div_le_div_of_nonneg_right ((hφ_hi q hq).trans (le_max_left M 0)) hpow_pos.le
  have hrpow_int : IntegrableOn (fun r : ℝ => r ^ (1 - 2 * p)) (Set.Ici (1 : ℝ)) := by
    have hIoi := integrableOn_Ioi_rpow_of_lt (a := 1 - 2 * p) (c := (1 / 2 : ℝ))
      (by linarith) (by norm_num)
    exact hIoi.mono_set (fun r (hr : (1 : ℝ) ≤ r) => show (1 / 2 : ℝ) < r by linarith)
  have hrpow_fin : (∫⁻ r in Set.Ici (1 : ℝ), ENNReal.ofReal (r ^ (1 - 2 * p))) < ⊤ := by
    have hfin := (hasFiniteIntegral_iff_norm _).mp hrpow_int.hasFiniteIntegral
    have hcongr : Set.EqOn (fun r : ℝ => ENNReal.ofReal ‖r ^ (1 - 2 * p)‖)
        (fun r : ℝ => ENNReal.ofReal (r ^ (1 - 2 * p))) (Set.Ici (1 : ℝ)) := by
      intro r hr
      dsimp only
      have hr0 : 0 ≤ r := le_trans zero_le_one hr
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hr0 _)]
    rwa [← setLIntegral_congr_fun measurableSet_Ici hcongr]
  have hrad := lintegral_radialRegion_const_div_rpow measurableSet_Ici Subset.rfl hM'_nn p
  rw [← omega_eq_radialRegion] at hrad
  refine hle_majorant.trans_lt ?_
  rw [hrad]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrpow_fin

private lemma annulus_const_lower_bound {c R p : ℝ} (hc : 0 ≤ c) (hR : 1 ≤ R) (hp : p ≤ 1) :
    ENNReal.ofReal (2 * Real.pi * c * Real.log R) ≤
      ∫⁻ q in annulus R, ENNReal.ofReal (c / (q.1 ^ 2 + q.2 ^ 2) ^ p) := by
  have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR
  have hrad := lintegral_radialRegion_const_div_rpow (S := Set.Icc (1 : ℝ) R)
    measurableSet_Icc Set.Icc_subset_Ici_self hc p
  rw [← annulus_eq_radialRegion (by linarith)] at hrad
  have hmono : ∫⁻ r in Set.Icc (1 : ℝ) R, ENNReal.ofReal r⁻¹ ≤
      ∫⁻ r in Set.Icc (1 : ℝ) R, ENNReal.ofReal (r ^ (1 - 2 * p)) := by
    refine setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ (fun r hr => ?_))
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_neg_one r]
    exact Real.rpow_le_rpow_of_exponent_le hr.1 (by linarith)
  have hinv_int : ∫⁻ r in Set.Icc (1 : ℝ) R, ENNReal.ofReal r⁻¹ = ENNReal.ofReal (Real.log R) := by
    have hcont : ContinuousOn (fun r : ℝ => r⁻¹) (Set.Icc (1 : ℝ) R) :=
      continuousOn_inv₀.mono (fun r hr => ne_of_gt (lt_of_lt_of_le zero_lt_one hr.1))
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (1 : ℝ) R)] (fun r : ℝ => r⁻¹) := by
      refine (ae_restrict_mem measurableSet_Icc).mono (fun r hr => ?_)
      have : 0 ≤ r := by linarith [hr.1]
      positivity
    have h0_notMem : (0 : ℝ) ∉ Set.uIcc 1 R := by
      rw [Set.uIcc_of_le hR]
      intro h0
      linarith [h0.1]
    rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc hnn,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR, integral_inv h0_notMem,
      div_one]
  calc
    ENNReal.ofReal (2 * Real.pi * c * Real.log R)
        = ENNReal.ofReal (2 * Real.pi * c) * ENNReal.ofReal (Real.log R) :=
          ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal (2 * Real.pi * c) * ∫⁻ r in Set.Icc (1 : ℝ) R, ENNReal.ofReal r⁻¹ := by
          rw [hinv_int]
    _ ≤ ENNReal.ofReal (2 * Real.pi * c) *
          ∫⁻ r in Set.Icc (1 : ℝ) R, ENNReal.ofReal (r ^ (1 - 2 * p)) :=
          mul_le_mul_right hmono _
    _ = ∫⁻ q in annulus R, ENNReal.ofReal (c / (q.1 ^ 2 + q.2 ^ 2) ^ p) := hrad.symm

private lemma not_integrableOn_of_le_one {φ : ℝ × ℝ → ℝ} {m p : ℝ} (hm : 0 < m)
    (hφ_lo : ∀ q ∈ omega, m ≤ |φ q|) (hp : p ≤ 1) :
    ¬ IntegrableOn (fun q : ℝ × ℝ => φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p) omega := by
  intro hint
  have hfin : (∫⁻ q in omega, ENNReal.ofReal ‖φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p‖) < ⊤ :=
    (hasFiniteIntegral_iff_norm _).mp hint.hasFiniteIntegral
  let K : ℝ := (∫⁻ q in omega, ENNReal.ofReal ‖φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p‖).toReal
  have hK_eq : (∫⁻ q in omega, ENNReal.ofReal ‖φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p‖) =
      ENNReal.ofReal K := (ENNReal.ofReal_toReal hfin.ne).symm
  have hK_nn : 0 ≤ K := ENNReal.toReal_nonneg
  have hpm : 0 < 2 * Real.pi * m := by positivity
  let R : ℝ := Real.exp (K / (2 * Real.pi * m) + 1)
  have hR_ge : 1 ≤ R := by
    dsimp only [R]
    rw [Real.one_le_exp_iff]
    positivity
  have hR_log : Real.log R = K / (2 * Real.pi * m) + 1 := Real.log_exp _
  have hlb : ENNReal.ofReal (K + 2 * Real.pi * m) ≤
      ∫⁻ q in omega, ENNReal.ofReal ‖φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p‖ := by
    have halg : 2 * Real.pi * m * Real.log R = K + 2 * Real.pi * m := by
      rw [hR_log]
      field_simp [hpm.ne']
    have hlow := annulus_const_lower_bound hm.le hR_ge hp
    rw [halg] at hlow
    have hcmp1 : (∫⁻ q in annulus R, ENNReal.ofReal (m / (q.1 ^ 2 + q.2 ^ 2) ^ p)) ≤
        ∫⁻ q in annulus R, ENNReal.ofReal ‖φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p‖ := by
      refine setLIntegral_mono_ae' (measurableSet_annulus R) (ae_of_all _ (fun q hq => ?_))
      refine ENNReal.ofReal_le_ofReal ?_
      have hq_pos : 0 < q.1 ^ 2 + q.2 ^ 2 := lt_of_lt_of_le zero_lt_one hq.1
      have hpow_pos : 0 < (q.1 ^ 2 + q.2 ^ 2) ^ p := Real.rpow_pos_of_pos hq_pos p
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpow_pos]
      exact div_le_div_of_nonneg_right (hφ_lo q hq.1) hpow_pos.le
    have hcmp2 : (∫⁻ q in annulus R, ENNReal.ofReal ‖φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p‖) ≤
        ∫⁻ q in omega, ENNReal.ofReal ‖φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p‖ :=
      MeasureTheory.lintegral_mono' (Measure.restrict_mono (annulus_subset_omega R) le_rfl) le_rfl
    exact hlow.trans (hcmp1.trans hcmp2)
  rw [hK_eq, ENNReal.ofReal_le_ofReal_iff hK_nn] at hlb
  linarith

/-! ### Step 3: Monotone Exhausting-Sequence Convergence (`1 < p`) -/

private lemma tendsto_exhausting_of_one_lt {φ : ℝ × ℝ → ℝ} {M p : ℝ}
    (hφ_cont : ContinuousOn φ omega) (hφ_hi : ∀ q ∈ omega, |φ q| ≤ M) (hp : 1 < p)
    {Ω_n : ℕ → Set (ℝ × ℝ)} (h_mono : Monotone Ω_n)
    (h_meas : ∀ n, MeasurableSet (Ω_n n)) (h_sub : ∀ n, Ω_n n ⊆ omega)
    (h_union : ⋃ n, Ω_n n = omega) :
    Tendsto (fun n => ∫ q in Ω_n n, φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p)
      atTop (nhds (∫ q in omega, φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p)) := by
  let f : ℝ × ℝ → ℝ := fun q => φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p
  let g : ℝ × ℝ → ℝ := omega.indicator f
  have hf_int : IntegrableOn f omega := integrableOn_of_one_lt hφ_cont hφ_hi hp
  have hg_int : Integrable g := (integrable_indicator_iff measurableSet_omega).mpr hf_int
  have hF_meas : ∀ n, AEStronglyMeasurable ((Ω_n n).indicator g) volume :=
    fun n => hg_int.aestronglyMeasurable.indicator (h_meas n)
  have hF_bound : ∀ n, ∀ᵐ q, ‖(Ω_n n).indicator g q‖ ≤ ‖g q‖ :=
    fun n => ae_of_all _ (fun q => norm_indicator_le_norm_self g q)
  have hF_lim : ∀ᵐ q, Tendsto (fun n => (Ω_n n).indicator g q) atTop (nhds (g q)) := by
    refine ae_of_all _ (fun q => ?_)
    by_cases hq : q ∈ omega
    · have hqU : q ∈ ⋃ n, Ω_n n := h_union ▸ hq
      rcases Set.mem_iUnion.mp hqU with ⟨N, hN⟩
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
      exact (Set.indicator_of_mem (h_mono hn hN) g).symm
    · have hnot : ∀ n, q ∉ Ω_n n := fun n hn => hq (h_sub n hn)
      have hzero : ∀ n, (Ω_n n).indicator g q = 0 := fun n => Set.indicator_of_notMem (hnot n) g
      have hg0 : g q = 0 := Set.indicator_of_notMem hq f
      simp_rw [hzero, hg0]
      exact tendsto_const_nhds
  have hdct := tendsto_integral_of_dominated_convergence (fun q => ‖g q‖) hF_meas hg_int.norm
    hF_bound hF_lim
  have hcongr_n : ∀ n, (∫ q, (Ω_n n).indicator g q) = ∫ q in Ω_n n, f q := by
    intro n
    rw [integral_indicator (h_meas n)]
    refine setIntegral_congr_fun (h_meas n) (fun q hq => ?_)
    exact Set.indicator_of_mem (h_sub n hq) f
  have hcongr_lim : (∫ q, g q) = ∫ q in omega, f q := integral_indicator measurableSet_omega
  simpa only [hcongr_n, hcongr_lim] using hdct

/-! ### Step 4: Connectedness, Constant Sign on `Ω`, and Annulus Divergence (`p ≤ 1`) -/

private lemma isPreconnected_omega : IsPreconnected omega := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
  have hf : Continuous f := by fun_prop
  have him : f '' (Set.Ici (1 : ℝ) ×ˢ (Set.univ : Set ℝ)) = omega := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_prod, Set.mem_Ici, Set.mem_univ, and_true,
      omega, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨⟨r, θ⟩, hr, h⟩
      rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
      have hsc := Real.cos_sq_add_sin_sq θ
      have h1 : 1 ≤ r ^ 2 := by nlinarith
      nlinarith
    · intro hxy
      let z : ℂ := ⟨x, y⟩
      have hz0 : z ≠ 0 := by
        intro hz
        have hx0 : x = 0 := congrArg Complex.re hz
        have hy0 : y = 0 := congrArg Complex.im hz
        rw [hx0, hy0] at hxy
        norm_num at hxy
      have hnorm : ‖z‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]
        dsimp [z]
        ring_nf
      refine ⟨(‖z‖, Complex.arg z), ?_, ?_⟩
      · rw [hnorm]
        exact Real.one_le_sqrt.mpr hxy
      · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        rw [Complex.cos_arg hz0, Complex.sin_arg z, mul_div_cancel₀ _ hnorm_pos.ne',
          mul_div_cancel₀ _ hnorm_pos.ne']
  rw [← him]
  exact ((convex_Ici (1 : ℝ)).isPreconnected.prod convex_univ.isPreconnected).image f
    hf.continuousOn

private lemma constant_sign_on_omega {φ : ℝ × ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hφ_cont : ContinuousOn φ omega) (hφ_lo : ∀ q ∈ omega, m ≤ |φ q|) :
    (∀ q ∈ omega, m ≤ φ q) ∨ (∀ q ∈ omega, φ q ≤ -m) := by
  have him_pre : IsPreconnected (φ '' omega) := isPreconnected_omega.image φ hφ_cont
  have hsub : φ '' omega ⊆ Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ) := by
    rintro _ ⟨q, hq, rfl⟩
    have hpos : 0 < |φ q| := lt_of_lt_of_le hm (hφ_lo q hq)
    have hne : φ q ≠ 0 := abs_pos.mp hpos
    exact hne.lt_or_gt.symm
  have hdisj : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) :=
    Set.disjoint_left.mpr (fun _ h1 h2 => lt_asymm h1 h2)
  rcases him_pre.subset_or_subset isOpen_Ioi isOpen_Iio hdisj hsub with hpos | hneg
  · refine Or.inl (fun q hq => ?_)
    have hq_pos : 0 < φ q := hpos ⟨q, hq, rfl⟩
    simpa only [abs_of_pos hq_pos] using hφ_lo q hq
  · refine Or.inr (fun q hq => ?_)
    have hq_neg : φ q < 0 := hneg ⟨q, hq, rfl⟩
    have hlo : m ≤ -φ q := by simpa only [abs_of_neg hq_neg] using hφ_lo q hq
    linarith

private lemma tendsto_annulus_of_le_one {φ : ℝ × ℝ → ℝ} {m p : ℝ} (hm : 0 < m)
    (hφ_cont : ContinuousOn φ omega) (hφ_lo : ∀ q ∈ omega, m ≤ |φ q|) (hp : p ≤ 1) :
    Tendsto (fun R : ℝ => |∫ q in annulus R, φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p|) atTop atTop := by
  have hsign := constant_sign_on_omega hm hφ_cont hφ_lo
  have hlog : Tendsto (fun R : ℝ => (2 * Real.pi * m) * Real.log R) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, fun R hR => ?_⟩) hlog
  have hR_nn : 0 ≤ R := by linarith
  have hK : IsCompact (annulus R) := isCompact_annulus hR_nn
  have hf_int : IntegrableOn (fun q : ℝ × ℝ => φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p) (annulus R) :=
    ((continuousOn_kernel hφ_cont p).mono (annulus_subset_omega R)).integrableOn_compact hK
  have hm_int : IntegrableOn (fun q : ℝ × ℝ => m / (q.1 ^ 2 + q.2 ^ 2) ^ p) (annulus R) :=
    ((continuousOn_const_kernel m p).mono (annulus_subset_omega R)).integrableOn_compact hK
  have hm_nn : 0 ≤ᵐ[volume.restrict (annulus R)]
      (fun q : ℝ × ℝ => m / (q.1 ^ 2 + q.2 ^ 2) ^ p) := by
    refine (ae_restrict_mem (measurableSet_annulus R)).mono (fun q hq => ?_)
    have hq_pos : 0 < q.1 ^ 2 + q.2 ^ 2 := lt_of_lt_of_le zero_lt_one hq.1
    exact div_nonneg hm.le (Real.rpow_pos_of_pos hq_pos p).le
  have hlow_int : 2 * Real.pi * m * Real.log R ≤
      ∫ q in annulus R, m / (q.1 ^ 2 + q.2 ^ 2) ^ p := by
    have hlow := annulus_const_lower_bound hm.le hR hp
    rw [← ofReal_integral_eq_lintegral_ofReal hm_int hm_nn] at hlow
    have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hm_nn)).mp hlow
  rcases hsign with hpos | hneg
  · have hmono : ∫ q in annulus R, m / (q.1 ^ 2 + q.2 ^ 2) ^ p ≤
        ∫ q in annulus R, φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p := by
      refine setIntegral_mono_on hm_int hf_int (measurableSet_annulus R) (fun q hq => ?_)
      have hq_pos : 0 < q.1 ^ 2 + q.2 ^ 2 := lt_of_lt_of_le zero_lt_one hq.1
      exact div_le_div_of_nonneg_right (hpos q hq.1) (Real.rpow_pos_of_pos hq_pos p).le
    exact (hlow_int.trans hmono).trans (le_abs_self _)
  · have hneg_int : IntegrableOn (fun q : ℝ × ℝ => (-m) / (q.1 ^ 2 + q.2 ^ 2) ^ p)
        (annulus R) :=
      hm_int.neg.congr_fun (fun q _ => by dsimp only [Pi.neg_apply]; exact (neg_div _ m).symm)
        (measurableSet_annulus R)
    have hmono : ∫ q in annulus R, φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p ≤
        ∫ q in annulus R, (-m) / (q.1 ^ 2 + q.2 ^ 2) ^ p := by
      refine setIntegral_mono_on hf_int hneg_int (measurableSet_annulus R) (fun q hq => ?_)
      have hq_pos : 0 < q.1 ^ 2 + q.2 ^ 2 := lt_of_lt_of_le zero_lt_one hq.1
      exact div_le_div_of_nonneg_right (hneg q hq.1) (Real.rpow_pos_of_pos hq_pos p).le
    have hneg_eq : (∫ q in annulus R, (-m) / (q.1 ^ 2 + q.2 ^ 2) ^ p) =
        - ∫ q in annulus R, m / (q.1 ^ 2 + q.2 ^ 2) ^ p := by
      simp_rw [neg_div]
      exact integral_neg _
    rw [hneg_eq] at hmono
    exact (hlow_int.trans (by linarith)).trans (neg_le_abs _)

end Problem4161

/-! ### Public Theorems (Primary `ℝ × ℝ` Cartesian Form) -/

/-- Demidovich Problem 4161 (`1 < p`, integrability): if `φ` is continuous on
`Ω = {(x, y) | 1 ≤ x² + y²}` and bounded by `|φ q| ≤ M` on `Ω`, then
`φ(x, y) / (x² + y²) ^ p` is `IntegrableOn` `Ω`. -/
public theorem integrableOn_problem4161_of_one_lt
    {φ : ℝ × ℝ → ℝ} {M p : ℝ}
    (hφ_cont : ContinuousOn φ {q : ℝ × ℝ | 1 ≤ q.1 ^ 2 + q.2 ^ 2})
    (hφ_hi : ∀ q ∈ {q : ℝ × ℝ | 1 ≤ q.1 ^ 2 + q.2 ^ 2}, |φ q| ≤ M)
    (hp : 1 < p) :
    IntegrableOn (fun q : ℝ × ℝ => φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p)
      {q : ℝ × ℝ | 1 ≤ q.1 ^ 2 + q.2 ^ 2} :=
  Problem4161.integrableOn_of_one_lt hφ_cont hφ_hi hp

/-- Demidovich Problem 4161 (`p ≤ 1`, non-integrability): if `0 < m ≤ |φ q|` on
`Ω = {(x, y) | 1 ≤ x² + y²}`, then `φ(x, y) / (x² + y²) ^ p` is not `IntegrableOn` `Ω`. -/
public theorem not_integrableOn_problem4161_of_le_one
    {φ : ℝ × ℝ → ℝ} {m p : ℝ} (hm : 0 < m)
    (hφ_lo : ∀ q ∈ {q : ℝ × ℝ | 1 ≤ q.1 ^ 2 + q.2 ^ 2}, m ≤ |φ q|)
    (hp : p ≤ 1) :
    ¬ IntegrableOn (fun q : ℝ × ℝ => φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p)
        {q : ℝ × ℝ | 1 ≤ q.1 ^ 2 + q.2 ^ 2} :=
  Problem4161.not_integrableOn_of_le_one hm hφ_lo hp

/-- Demidovich Problem 4161 (convergence iff `1 < p`): for `φ` continuous on
`Ω = {(x, y) | 1 ≤ x² + y²}` with `0 < m ≤ |φ q| ≤ M`,
`IntegrableOn (fun q => φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p) Ω ↔ 1 < p`. -/
public theorem integrableOn_problem4161_iff
    {φ : ℝ × ℝ → ℝ} {m M p : ℝ} (hm : 0 < m)
    (hφ_cont : ContinuousOn φ {q : ℝ × ℝ | 1 ≤ q.1 ^ 2 + q.2 ^ 2})
    (hφ_lo : ∀ q ∈ {q : ℝ × ℝ | 1 ≤ q.1 ^ 2 + q.2 ^ 2}, m ≤ |φ q|)
    (hφ_hi : ∀ q ∈ {q : ℝ × ℝ | 1 ≤ q.1 ^ 2 + q.2 ^ 2}, |φ q| ≤ M) :
    IntegrableOn (fun q : ℝ × ℝ => φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p)
        {q : ℝ × ℝ | 1 ≤ q.1 ^ 2 + q.2 ^ 2} ↔ 1 < p := by
  constructor
  · intro hint
    by_contra hp
    exact not_integrableOn_problem4161_of_le_one hm hφ_lo (not_lt.mp hp) hint
  · intro hp
    exact integrableOn_problem4161_of_one_lt hφ_cont hφ_hi hp

/-- Demidovich Problem 4161 (`1 < p`, monotone exhausting-sequence convergence):
for any monotone sequence `Ω_n` of measurable subsets of `Ω = {q | 1 ≤ q.1² + q.2²}` with
`⋃ n, Ω_n n = Ω`, `∫ q in Ω_n n, φ q / (q.1² + q.2²)^p` converges to the improper integral
over `Ω`. -/
public theorem tendsto_integral_exhausting_of_one_lt
    {φ : ℝ × ℝ → ℝ} {M p : ℝ}
    (hφ_cont : ContinuousOn φ {q : ℝ × ℝ | 1 ≤ q.1 ^ 2 + q.2 ^ 2})
    (hφ_hi : ∀ q ∈ {q : ℝ × ℝ | 1 ≤ q.1 ^ 2 + q.2 ^ 2}, |φ q| ≤ M)
    (hp : 1 < p) {Ω_n : ℕ → Set (ℝ × ℝ)}
    (h_mono : Monotone Ω_n) (h_meas : ∀ n, MeasurableSet (Ω_n n))
    (h_sub : ∀ n, Ω_n n ⊆ {q : ℝ × ℝ | 1 ≤ q.1 ^ 2 + q.2 ^ 2})
    (h_union : ⋃ n, Ω_n n = {q : ℝ × ℝ | 1 ≤ q.1 ^ 2 + q.2 ^ 2}) :
    Tendsto (fun n => ∫ q in Ω_n n, φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p)
      atTop (nhds (∫ q in {q : ℝ × ℝ | 1 ≤ q.1 ^ 2 + q.2 ^ 2}, φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p)) :=
  Problem4161.tendsto_exhausting_of_one_lt hφ_cont hφ_hi hp h_mono h_meas h_sub h_union

/-- Demidovich Problem 4161 (`p ≤ 1`, annulus exhaustion divergence):
along the annulus exhaustion `A(R) = {q | 1 ≤ q.1² + q.2² ∧ q.1² + q.2² ≤ R²}`,
`|∫ q in A(R), φ q / (q.1² + q.2²)^p| → +∞` as `R → +∞`. -/
public theorem tendsto_annulus_integral_of_le_one
    {φ : ℝ × ℝ → ℝ} {m p : ℝ} (hm : 0 < m)
    (hφ_cont : ContinuousOn φ {q : ℝ × ℝ | 1 ≤ q.1 ^ 2 + q.2 ^ 2})
    (hφ_lo : ∀ q ∈ {q : ℝ × ℝ | 1 ≤ q.1 ^ 2 + q.2 ^ 2}, m ≤ |φ q|)
    (hp : p ≤ 1) :
    Tendsto
      (fun R : ℝ =>
        |∫ q in {q : ℝ × ℝ | 1 ≤ q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2},
          φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p|)
      atTop atTop :=
  Problem4161.tendsto_annulus_of_le_one hm hφ_cont hφ_lo hp

/-- Discrete exhausting-sequence divergence for `p ≤ 1` along
`A(n + 1) = {q | 1 ≤ q.1² + q.2² ∧ q.1² + q.2² ≤ (n + 1)²}`. -/
public theorem tendsto_annulus_integral_nat_of_le_one
    {φ : ℝ × ℝ → ℝ} {m p : ℝ} (hm : 0 < m)
    (hφ_cont : ContinuousOn φ {q : ℝ × ℝ | 1 ≤ q.1 ^ 2 + q.2 ^ 2})
    (hφ_lo : ∀ q ∈ {q : ℝ × ℝ | 1 ≤ q.1 ^ 2 + q.2 ^ 2}, m ≤ |φ q|)
    (hp : p ≤ 1) :
    Tendsto
      (fun n : ℕ =>
        |∫ q in {q : ℝ × ℝ | 1 ≤ q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 ≤ ((n : ℝ) + 1) ^ 2},
          φ q / (q.1 ^ 2 + q.2 ^ 2) ^ p|)
      atTop atTop :=
  (tendsto_annulus_integral_of_le_one hm hφ_cont hφ_lo hp).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-! ### Optional `EuclideanSpace ℝ (Fin 2)` Equivalences -/

namespace Problem4161

private noncomputable def euc2ToCart : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma mp_euc2ToCart : MeasurePreserving euc2ToCart volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma continuous_euc2ToCart_symm : Continuous euc2ToCart.symm := by
  have hlin : Continuous (MeasurableEquiv.finTwoArrow.symm : ℝ × ℝ → Fin 2 → ℝ) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  exact (PiLp.continuous_toLp 2 _).comp hlin

private lemma euc2ToCart_symm_coords (x y : ℝ) :
    euc2ToCart.symm (x, y) 0 = x ∧ euc2ToCart.symm (x, y) 1 = y := by
  have h : euc2ToCart (euc2ToCart.symm (x, y)) = (x, y) := euc2ToCart.apply_symm_apply (x, y)
  rcases Prod.ext_iff.mp h with ⟨h0, h1⟩
  exact ⟨h0, h1⟩

private lemma norm_sq_euc2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma euc2ToCart_symm_preimage_omega :
    euc2ToCart.symm ⁻¹' {v : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖v‖} = omega := by
  ext ⟨x, y⟩
  rcases euc2ToCart_symm_coords x y with ⟨h0, h1⟩
  have hnorm : 1 ≤ ‖euc2ToCart.symm (x, y)‖ ↔ 1 ≤ x ^ 2 + y ^ 2 := by
    rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), one_pow, norm_sq_euc2, h0, h1]
  simpa only [Set.mem_preimage, omega, Set.mem_ofPred_eq] using hnorm

private lemma euc2_rpow_eq (v : EuclideanSpace ℝ (Fin 2)) (p : ℝ) :
    ‖v‖ ^ (2 * p) = (v 0 ^ 2 + v 1 ^ 2) ^ p := by
  rw [← norm_sq_euc2, ← Real.rpow_two ‖v‖, ← Real.rpow_mul (norm_nonneg v)]

end Problem4161

/-- `EuclideanSpace ℝ (Fin 2)` equivalence for Demidovich Problem 4161:
`IntegrableOn (fun v => φ v / ‖v‖ ^ (2 * p)) {v | 1 ≤ ‖v‖} ↔ 1 < p`. -/
public theorem integrableOn_problem4161_euclidean_iff
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {m M p : ℝ} (hm : 0 < m)
    (hφ_cont : ContinuousOn φ {v : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖v‖})
    (hφ_lo : ∀ v ∈ {v : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖v‖}, m ≤ |φ v|)
    (hφ_hi : ∀ v ∈ {v : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖v‖}, |φ v| ≤ M) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 2) => φ v / ‖v‖ ^ (2 * p))
        {v : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖v‖} ↔ 1 < p := by
  let ψ : ℝ × ℝ → ℝ := φ ∘ Problem4161.euc2ToCart.symm
  have hψ_cont : ContinuousOn ψ Problem4161.omega := by
    refine hφ_cont.comp Problem4161.continuous_euc2ToCart_symm.continuousOn (fun q hq => ?_)
    rwa [← Problem4161.euc2ToCart_symm_preimage_omega] at hq
  have hψ_lo : ∀ q ∈ Problem4161.omega, m ≤ |ψ q| := fun q hq =>
    hφ_lo _ (by rwa [← Problem4161.euc2ToCart_symm_preimage_omega] at hq)
  have hψ_hi : ∀ q ∈ Problem4161.omega, |ψ q| ≤ M := fun q hq =>
    hφ_hi _ (by rwa [← Problem4161.euc2ToCart_symm_preimage_omega] at hq)
  have hiff_cart := integrableOn_problem4161_iff (p := p) hm hψ_cont hψ_lo hψ_hi
  have hmp :
      IntegrableOn (fun v : EuclideanSpace ℝ (Fin 2) => φ v / ‖v‖ ^ (2 * p))
          {v : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖v‖} ↔
        IntegrableOn (fun q : ℝ × ℝ => ψ q / (q.1 ^ 2 + q.2 ^ 2) ^ p) Problem4161.omega := by
    have hpre := (Problem4161.mp_euc2ToCart.symm.integrableOn_comp_preimage
      Problem4161.euc2ToCart.symm.measurableEmbedding
      (f := fun v : EuclideanSpace ℝ (Fin 2) => φ v / ‖v‖ ^ (2 * p))
      (s := {v : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖v‖})).symm
    have hcongr : (fun q : ℝ × ℝ => (fun v : EuclideanSpace ℝ (Fin 2) => φ v / ‖v‖ ^ (2 * p))
          (Problem4161.euc2ToCart.symm q)) =
        fun q : ℝ × ℝ => ψ q / (q.1 ^ 2 + q.2 ^ 2) ^ p := by
      ext ⟨x, y⟩
      rcases Problem4161.euc2ToCart_symm_coords x y with ⟨h0, h1⟩
      dsimp only [ψ, Function.comp_apply]
      rw [Problem4161.euc2_rpow_eq _ p, h0, h1]
    rw [Problem4161.euc2ToCart_symm_preimage_omega] at hpre
    simpa only [Function.comp_def, hcongr] using hpre
  exact hmp.trans hiff_cart
