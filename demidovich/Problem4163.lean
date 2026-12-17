/-
Problem: Demidovich Problem 4163 (PDF p. 314 / book p. 302 — Improper Double Integrals, §9)
Determine for which real p ∈ ℝ the improper double integral over the horizontal strip
  S = {(x, y) ∈ ℝ² | 0 ≤ y ≤ 1}
converges vs. diverges:
  ∬_{0 ≤ y ≤ 1} (φ(x, y) / (1 + x² + y²)^p) dx dy,
where φ : ℝ × ℝ → ℝ is continuous on S and satisfies 0 < m ≤ |φ(x, y)| ≤ M on S.
Result: Converges (and is Lebesgue integrable over S) iff 1 / 2 < p, and diverges iff p ≤ 1 / 2.

Lean version: leanprover/lean4:v4.36.0 (Lake 5.0.0)
Mathlib revision: v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/

module

public import Mathlib

set_option linter.style.header false

/-!
# Demidovich Problem 4163 — Convergence of an Improper Double Integral on a Strip

Formalization of the convergence criterion for
`∬_{0 ≤ y ≤ 1} φ(x, y) / (1 + x ^ 2 + y ^ 2) ^ p dx dy` on `S = {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1}`,
where `φ` is continuous on `S` and `0 < m ≤ |φ q| ≤ M` on `S`:
1. For `1 / 2 < p`: comparing `|φ q| / (1 + x ^ 2 + y ^ 2) ^ p ≤ M / (1 + x ^ 2) ^ p` reduces
   2D `IntegrableOn` on `S = univ ×ˢ Icc 0 1` to 1D `Integrable` of `(1 + x ^ 2) ^ (-p)` (bounded
   by `1` on `[0, 1]` and `x ^ (-2 p)` on `(1 / 2, +∞)`, with `-2 p < -1`, mirrored to `(-∞, 0]`)
   via `Integrable.mul_prod`, and yields monotone exhausting-sequence convergence by dominated
   convergence.
2. For `p ≤ 1 / 2`: connectedness of `S = univ ×ˢ Icc 0 1` forces constant sign (`m ≤ φ` or
   `φ ≤ -m`) on `S`; comparing `1 + x ^ 2 + y ^ 2 ≤ 3 * x ^ 2` on `[1, R] × [0, 1]` gives
   `(1 + x ^ 2 + y ^ 2) ^ p ≤ Real.sqrt 3 * x`, yielding the strip-box lower bound
   `(m / Real.sqrt 3) * Real.log R → +∞` on `Icc (-R) R ×ˢ Icc 0 1` and `¬ IntegrableOn`.
3. Equivalent `EuclideanSpace ℝ (Fin 2)` criterion `integrableOn_problem4163_euclidean_iff`.

- Lean version: `leanprover/lean4:v4.36.0` (Lake `5.0.0`)
- Mathlib revision: `v4.36.0`
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace Problem4163

/-! ### Domain Set, Continuity, and 1D Upper Comparison Kernel -/

private def strip : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1}

private lemma strip_eq_prod : strip = Set.univ ×ˢ Set.Icc (0 : ℝ) 1 := by
  ext ⟨x, y⟩
  exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩

private lemma measurableSet_strip : MeasurableSet strip := by
  rw [strip_eq_prod]
  exact MeasurableSet.univ.prod measurableSet_Icc

private lemma isPreconnected_strip : IsPreconnected strip := by
  rw [strip_eq_prod]
  exact isPreconnected_univ.prod isPreconnected_Icc

private lemma base_pos (x y : ℝ) : 0 < 1 + x ^ 2 + y ^ 2 := by
  positivity

private lemma continuousOn_kernel {φ : ℝ × ℝ → ℝ} (hφ : ContinuousOn φ strip) (p : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => φ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p) strip := by
  refine hφ.div ?_ (fun q _ => (Real.rpow_pos_of_pos (base_pos q.1 q.2) p).ne')
  exact Continuous.continuousOn
    (Continuous.rpow_const (by fun_prop) (fun q => Or.inl (base_pos q.1 q.2).ne'))

private noncomputable def h1d (p x : ℝ) : ℝ :=
  1 / (1 + x ^ 2) ^ p

private lemma h1d_nonneg (p x : ℝ) : 0 ≤ h1d p x :=
  div_nonneg zero_le_one (Real.rpow_pos_of_pos (by positivity : 0 < 1 + x ^ 2) p).le

private lemma h1d_neg (p x : ℝ) : h1d p (-x) = h1d p x := by
  dsimp only [h1d]
  rw [neg_sq]

private lemma continuous_h1d (p : ℝ) : Continuous (h1d p) := by
  refine continuous_const.div ?_
    (fun x => (Real.rpow_pos_of_pos (by positivity : 0 < 1 + x ^ 2) p).ne')
  exact Continuous.rpow_const (by fun_prop)
    (fun x => Or.inl (by positivity : (1 + x ^ 2 : ℝ) ≠ 0))

private lemma integrableOn_h1d_Ici {p : ℝ} (hp : (1 / 2 : ℝ) < p) :
    IntegrableOn (h1d p) (Set.Ici (0 : ℝ)) := by
  have h1 : IntegrableOn (h1d p) (Set.Icc (0 : ℝ) 1) :=
    (continuous_h1d p).continuousOn.integrableOn_Icc
  have h2 : IntegrableOn (h1d p) (Set.Ioi (1 / 2 : ℝ)) := by
    have hdom : IntegrableOn (fun x : ℝ => x ^ (-(2 * p))) (Set.Ioi (1 / 2 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
    refine hdom.mono' ((continuous_h1d p).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono (fun x hx => ?_)
    have hx_pos : 0 < x := lt_trans (by norm_num) hx
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
    have hpow_le : x ^ (2 * p) ≤ (1 + x ^ 2) ^ p := by
      calc
        x ^ (2 * p) = (x ^ (2 : ℝ)) ^ p := Real.rpow_mul hx_pos.le 2 p
        _ = (x ^ 2) ^ p := by rw [Real.rpow_two]
        _ ≤ (1 + x ^ 2) ^ p := Real.rpow_le_rpow hx2_pos.le (by linarith) (by linarith)
    have hxpow_pos : 0 < x ^ (2 * p) := Real.rpow_pos_of_pos hx_pos (2 * p)
    rw [Real.norm_of_nonneg (h1d_nonneg p x)]
    dsimp only [h1d]
    rw [Real.rpow_neg hx_pos.le, one_div]
    exact inv_anti₀ hxpow_pos hpow_le
  have hsub : Set.Ici (0 : ℝ) ⊆ Set.Icc (0 : ℝ) 1 ∪ Set.Ioi (1 / 2 : ℝ) := by
    intro x (hx : 0 ≤ x)
    rcases le_or_gt x 1 with hle | hgt
    · exact Or.inl ⟨hx, hle⟩
    · exact Or.inr (show (1 / 2 : ℝ) < x by linarith)
  exact (integrableOn_union.mpr ⟨h1, h2⟩).mono_set hsub

private lemma integrable_h1d_of_half_lt {p : ℝ} (hp : (1 / 2 : ℝ) < p) : Integrable (h1d p) := by
  have hIci : IntegrableOn (h1d p) (Set.Ici (0 : ℝ)) := integrableOn_h1d_Ici hp
  have hIic : IntegrableOn (h1d p) (Set.Iic (0 : ℝ)) := by
    have hpre : Neg.neg ⁻¹' Set.Ici (0 : ℝ) = Set.Iic (0 : ℝ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic, neg_nonneg]
    have hcomp := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := h1d p) (s := Set.Ici (0 : ℝ))).mpr hIci
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun x _ => h1d_neg p x) measurableSet_Iic
  have huniv : Set.Iic (0 : ℝ) ∪ Set.Ici (0 : ℝ) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true]
    exact le_total x 0
  rw [← integrableOn_univ, ← huniv]
  exact integrableOn_union.mpr ⟨hIic, hIci⟩

/-! ### Step 1: Upper Comparison and Exhausting-Sequence Convergence (`1 / 2 < p`) -/

private lemma integrableOn_of_half_lt {φ : ℝ × ℝ → ℝ} {M p : ℝ}
    (hφ_cont : ContinuousOn φ strip) (hφ_hi : ∀ q ∈ strip, |φ q| ≤ M)
    (hp : (1 / 2 : ℝ) < p) :
    IntegrableOn (fun q : ℝ × ℝ => φ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p) strip := by
  have h1x : Integrable (fun x : ℝ => M * h1d p x) :=
    (integrable_h1d_of_half_lt hp).const_mul M
  have h1y : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.integrableOn_Icc
  have hprod : Integrable (fun q : ℝ × ℝ => (M * h1d p q.1) * (1 : ℝ))
      (((volume : Measure ℝ).restrict Set.univ).prod
        ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) :=
    (h1x.mono_measure (by rw [Measure.restrict_univ])).mul_prod h1y
  rw [Measure.prod_restrict, ← strip_eq_prod] at hprod
  change Integrable (fun q : ℝ × ℝ => (M * h1d p q.1) * (1 : ℝ))
    ((volume : Measure (ℝ × ℝ)).restrict strip) at hprod
  have hdom : IntegrableOn (fun q : ℝ × ℝ => M * h1d p q.1) strip := by
    change Integrable (fun q : ℝ × ℝ => M * h1d p q.1)
      ((volume : Measure (ℝ × ℝ)).restrict strip)
    simpa only [mul_one] using hprod
  refine hdom.mono' ((continuousOn_kernel hφ_cont p).aestronglyMeasurable measurableSet_strip) ?_
  refine (ae_restrict_mem measurableSet_strip).mono (fun q hq => ?_)
  have hb1 : 0 < (1 + q.1 ^ 2) ^ p := Real.rpow_pos_of_pos (by positivity) p
  have hb2 : 0 < (1 + q.1 ^ 2 + q.2 ^ 2) ^ p := Real.rpow_pos_of_pos (base_pos q.1 q.2) p
  have hden : (1 + q.1 ^ 2) ^ p ≤ (1 + q.1 ^ 2 + q.2 ^ 2) ^ p :=
    Real.rpow_le_rpow (by positivity) (by linarith [sq_nonneg q.2]) (by linarith)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hb2]
  calc
    |φ q| / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p
        ≤ |φ q| / (1 + q.1 ^ 2) ^ p := div_le_div_of_nonneg_left (abs_nonneg _) hb1 hden
    _ ≤ M / (1 + q.1 ^ 2) ^ p := div_le_div_of_nonneg_right (hφ_hi q hq) hb1.le
    _ = M * h1d p q.1 := by dsimp only [h1d]; ring

private lemma tendsto_exhausting_of_half_lt {φ : ℝ × ℝ → ℝ} {M p : ℝ}
    (hφ_cont : ContinuousOn φ strip) (hφ_hi : ∀ q ∈ strip, |φ q| ≤ M)
    (hp : (1 / 2 : ℝ) < p) {Ω_n : ℕ → Set (ℝ × ℝ)} (h_mono : Monotone Ω_n)
    (h_meas : ∀ n, MeasurableSet (Ω_n n)) (h_sub : ∀ n, Ω_n n ⊆ strip)
    (h_union : ⋃ n, Ω_n n = strip) :
    Tendsto (fun n => ∫ q in Ω_n n, φ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p)
      atTop (nhds (∫ q in strip, φ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p)) := by
  let f : ℝ × ℝ → ℝ := fun q => φ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p
  let g : ℝ × ℝ → ℝ := strip.indicator f
  have hf_int : IntegrableOn f strip := integrableOn_of_half_lt hφ_cont hφ_hi hp
  have hg_int : Integrable g := (integrable_indicator_iff measurableSet_strip).mpr hf_int
  have hF_meas : ∀ n, AEStronglyMeasurable ((Ω_n n).indicator g) volume :=
    fun n => hg_int.aestronglyMeasurable.indicator (h_meas n)
  have hF_bound : ∀ n, ∀ᵐ q, ‖(Ω_n n).indicator g q‖ ≤ ‖g q‖ :=
    fun n => ae_of_all _ (fun q => norm_indicator_le_norm_self g q)
  have hF_lim : ∀ᵐ q, Tendsto (fun n => (Ω_n n).indicator g q) atTop (nhds (g q)) := by
    refine ae_of_all _ (fun q => ?_)
    by_cases hq : q ∈ strip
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
  have hcongr_lim : (∫ q, g q) = ∫ q in strip, f q := integral_indicator measurableSet_strip
  simpa only [hcongr_n, hcongr_lim] using hdct

/-! ### Step 2: Lower Comparison, Constant Sign, and Strip Divergence (`p ≤ 1 / 2`) -/

private lemma rpow_le_sqrt3_mul {x y p : ℝ} (hx : 1 ≤ x) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hp : p ≤ (1 / 2 : ℝ)) :
    (1 + x ^ 2 + y ^ 2) ^ p ≤ Real.sqrt 3 * x := by
  have hx0 : 0 ≤ x := by linarith
  have h1_le : 1 ≤ 1 + x ^ 2 + y ^ 2 := by linarith [sq_nonneg x, sq_nonneg y]
  have hy_sq : y ^ 2 ≤ 1 := by nlinarith
  have hx_sq : 1 ≤ x ^ 2 := by nlinarith
  have h3x2 : 1 + x ^ 2 + y ^ 2 ≤ 3 * x ^ 2 := by linarith
  calc
    (1 + x ^ 2 + y ^ 2) ^ p
        ≤ (1 + x ^ 2 + y ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1_le hp
    _ ≤ (3 * x ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith) h3x2 (by norm_num)
    _ = Real.sqrt (3 * x ^ 2) := (Real.sqrt_eq_rpow (3 * x ^ 2)).symm
    _ = Real.sqrt 3 * Real.sqrt (x ^ 2) := Real.sqrt_mul (by norm_num) (x ^ 2)
    _ = Real.sqrt 3 * x := by rw [Real.sqrt_sq hx0]

private lemma inv_rpow_ge_div_sqrt3_mul {m x y p : ℝ} (hm : 0 ≤ m) (hx : 1 ≤ x) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (hp : p ≤ (1 / 2 : ℝ)) :
    m / (Real.sqrt 3 * x) ≤ m / (1 + x ^ 2 + y ^ 2) ^ p :=
  div_le_div_of_nonneg_left hm (Real.rpow_pos_of_pos (base_pos x y) p)
    (rpow_le_sqrt3_mul hx hy0 hy1 hp)

private lemma box_pos_log_integral (m : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    ∫ q in Set.Icc (1 : ℝ) R ×ˢ Set.Icc (0 : ℝ) 1, m / (Real.sqrt 3 * q.1) =
      (m / Real.sqrt 3) * Real.log R := by
  have hcongr : (fun q : ℝ × ℝ => m / (Real.sqrt 3 * q.1)) =
      fun q : ℝ × ℝ => ((m / Real.sqrt 3) * q.1⁻¹) * (1 : ℝ) := by
    ext ⟨x, y⟩
    ring
  rw [hcongr]
  have hprod :
      (∫ q in Set.Icc (1 : ℝ) R ×ˢ Set.Icc (0 : ℝ) 1, ((m / Real.sqrt 3) * q.1⁻¹) * (1 : ℝ)) =
        (∫ x in Set.Icc (1 : ℝ) R, (m / Real.sqrt 3) * x⁻¹) *
          ∫ _y in Set.Icc (0 : ℝ) 1, (1 : ℝ) :=
    setIntegral_prod_mul (μ := volume) (ν := volume)
      (fun x : ℝ => (m / Real.sqrt 3) * x⁻¹) (fun _ : ℝ => (1 : ℝ))
      (Set.Icc (1 : ℝ) R) (Set.Icc (0 : ℝ) 1)
  have hx_int : ∫ x in Set.Icc (1 : ℝ) R, (m / Real.sqrt 3) * x⁻¹ =
      (m / Real.sqrt 3) * Real.log R := by
    have h0 : (0 : ℝ) ∉ Set.uIcc 1 R := by
      rw [Set.uIcc_of_le hR]
      intro hx
      linarith [hx.1]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR,
      intervalIntegral.integral_const_mul, integral_inv h0, div_one]
  have hy_int : ∫ _y in Set.Icc (0 : ℝ) 1, (1 : ℝ) = 1 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  rw [hprod, hx_int, hy_int, mul_one]

private lemma integrableOn_log_lower_kernel (m R : ℝ) :
    IntegrableOn (fun q : ℝ × ℝ => m / (Real.sqrt 3 * q.1))
      (Set.Icc (1 : ℝ) R ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hcont : ContinuousOn (fun q : ℝ × ℝ => m / (Real.sqrt 3 * q.1))
      (Set.Icc (1 : ℝ) R ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_const.div (by fun_prop) (fun q hq => ?_)
    have hsqrt : (0 : ℝ) < Real.sqrt 3 := by positivity
    have hq1 : (0 : ℝ) < q.1 := lt_of_lt_of_le zero_lt_one hq.1.1
    exact (mul_pos hsqrt hq1).ne'
  exact hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private lemma not_integrableOn_of_le_half {φ : ℝ × ℝ → ℝ} {m p : ℝ} (hm : 0 < m)
    (hφ_lo : ∀ q ∈ strip, m ≤ |φ q|) (hp : p ≤ (1 / 2 : ℝ)) :
    ¬ IntegrableOn (fun q : ℝ × ℝ => φ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p) strip := by
  intro hint
  let f : ℝ × ℝ → ℝ := fun q => φ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p
  let K : ℝ := ∫ q in strip, ‖f q‖
  have hK_nn : 0 ≤ K := integral_nonneg (fun _ => norm_nonneg _)
  have hms_pos : 0 < m / Real.sqrt 3 := by positivity
  let R : ℝ := Real.exp ((K + 1) * Real.sqrt 3 / m)
  have hR_ge : 1 ≤ R := by
    dsimp only [R]
    rw [Real.one_le_exp_iff]
    positivity
  let B : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) R ×ˢ Set.Icc (0 : ℝ) 1
  have hB_sub : B ⊆ strip := fun _ ⟨_, hy⟩ => hy
  have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hint_norm_B : IntegrableOn (fun q => ‖f q‖) B := IntegrableOn.mono_set hint.norm hB_sub
  have hmono1 : ∫ q in B, m / (Real.sqrt 3 * q.1) ≤ ∫ q in B, ‖f q‖ := by
    refine setIntegral_mono_on (integrableOn_log_lower_kernel m R) hint_norm_B hB_meas ?_
    intro q hq
    have hpow_pos : 0 < (1 + q.1 ^ 2 + q.2 ^ 2) ^ p := Real.rpow_pos_of_pos (base_pos q.1 q.2) p
    have hlb : m / (Real.sqrt 3 * q.1) ≤ m / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p :=
      inv_rpow_ge_div_sqrt3_mul hm.le hq.1.1 hq.2.1 hq.2.2 hp
    have hphi : m / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p ≤ |φ q| / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p :=
      div_le_div_of_nonneg_right (hφ_lo q hq.2) hpow_pos.le
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpow_pos]
    exact hlb.trans hphi
  have hmono2 : ∫ q in B, ‖f q‖ ≤ K :=
    setIntegral_mono_set hint.norm (ae_of_all _ (fun _ => norm_nonneg _))
      (Eventually.of_forall (fun _ h => hB_sub h))
  have halg : (m / Real.sqrt 3) * Real.log R = K + 1 := by
    dsimp only [R]
    rw [Real.log_exp]
    field_simp [hms_pos.ne', (show (0 : ℝ) < Real.sqrt 3 by positivity).ne', hm.ne']
  have hlog_eq : ∫ q in B, m / (Real.sqrt 3 * q.1) = K + 1 := by
    rw [box_pos_log_integral m hR_ge, halg]
  linarith

private lemma constant_sign_on_strip {φ : ℝ × ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hφ_cont : ContinuousOn φ strip) (hφ_lo : ∀ q ∈ strip, m ≤ |φ q|) :
    (∀ q ∈ strip, m ≤ φ q) ∨ (∀ q ∈ strip, φ q ≤ -m) := by
  have him_pre : IsPreconnected (φ '' strip) := isPreconnected_strip.image φ hφ_cont
  have hsub : φ '' strip ⊆ Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ) := by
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

private lemma strip_box_lower_bound_of_pos {ψ : ℝ × ℝ → ℝ} {m p : ℝ} (hm : 0 ≤ m)
    (hψ_cont : ContinuousOn ψ strip) (hψ_lo : ∀ q ∈ strip, m ≤ ψ q) (hp : p ≤ (1 / 2 : ℝ))
    {R : ℝ} (hR : 1 ≤ R) :
    (m / Real.sqrt 3) * Real.log R ≤
      ∫ q in Set.Icc (-R) R ×ˢ Set.Icc (0 : ℝ) 1, ψ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p := by
  let Bpos : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) R ×ˢ Set.Icc (0 : ℝ) 1
  let Bsym : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (0 : ℝ) 1
  have hBpos_sub : Bpos ⊆ Bsym := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨⟨by linarith [hx.1], hx.2⟩, hy⟩
  have hBsym_sub : Bsym ⊆ strip := fun _ ⟨_, hy⟩ => hy
  have hBpos_meas : MeasurableSet Bpos := measurableSet_Icc.prod measurableSet_Icc
  have hsym_int : IntegrableOn (fun q : ℝ × ℝ => ψ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p) Bsym :=
    ((continuousOn_kernel hψ_cont p).mono hBsym_sub).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hpos_int : IntegrableOn (fun q : ℝ × ℝ => ψ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p) Bpos :=
    hsym_int.mono_set hBpos_sub
  have hmono1 : ∫ q in Bpos, m / (Real.sqrt 3 * q.1) ≤
      ∫ q in Bpos, ψ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p := by
    refine setIntegral_mono_on (integrableOn_log_lower_kernel m R) hpos_int hBpos_meas ?_
    intro q hq
    have hpow_pos : 0 < (1 + q.1 ^ 2 + q.2 ^ 2) ^ p := Real.rpow_pos_of_pos (base_pos q.1 q.2) p
    exact (inv_rpow_ge_div_sqrt3_mul hm hq.1.1 hq.2.1 hq.2.2 hp).trans
      (div_le_div_of_nonneg_right (hψ_lo q hq.2) hpow_pos.le)
  have hnn : 0 ≤ᵐ[volume.restrict Bsym]
      (fun q : ℝ × ℝ => ψ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p) := by
    refine (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono (fun q hq => ?_)
    exact div_nonneg (hm.trans (hψ_lo q (hBsym_sub hq)))
      (Real.rpow_pos_of_pos (base_pos q.1 q.2) p).le
  have hmono2 : ∫ q in Bpos, ψ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p ≤
      ∫ q in Bsym, ψ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p :=
    setIntegral_mono_set hsym_int hnn (Eventually.of_forall (fun _ hx => hBpos_sub hx))
  rw [← box_pos_log_integral m hR]
  exact hmono1.trans hmono2

private lemma tendsto_strip_box_of_le_half {φ : ℝ × ℝ → ℝ} {m p : ℝ} (hm : 0 < m)
    (hφ_cont : ContinuousOn φ strip) (hφ_lo : ∀ q ∈ strip, m ≤ |φ q|)
    (hp : p ≤ (1 / 2 : ℝ)) :
    Tendsto
      (fun R : ℝ =>
        |∫ q in Set.Icc (-R) R ×ˢ Set.Icc (0 : ℝ) 1, φ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p|)
      atTop atTop := by
  have hsign := constant_sign_on_strip hm hφ_cont hφ_lo
  have hlog : Tendsto (fun R : ℝ => (m / Real.sqrt 3) * Real.log R) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, fun R hR => ?_⟩) hlog
  rcases hsign with hpos | hneg
  · exact (strip_box_lower_bound_of_pos hm.le hφ_cont hpos hp hR).trans (le_abs_self _)
  · have hlb := strip_box_lower_bound_of_pos hm.le hφ_cont.neg
      (fun q hq => by dsimp only [Pi.neg_apply]; linarith [hneg q hq]) hp hR
    have hneg_eq : (∫ q in Set.Icc (-R) R ×ˢ Set.Icc (0 : ℝ) 1,
        (-φ) q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p) =
        - ∫ q in Set.Icc (-R) R ×ˢ Set.Icc (0 : ℝ) 1, φ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p := by
      simp_rw [Pi.neg_apply, neg_div]
      exact integral_neg _
    rw [hneg_eq] at hlb
    exact hlb.trans (neg_le_abs _)

end Problem4163

/-! ### Public Theorems (Primary `ℝ × ℝ` Cartesian Form) -/

/-- Demidovich Problem 4163 (`1 / 2 < p`, integrability): if `φ` is continuous on the strip
`S = {(x, y) | 0 ≤ y ≤ 1}` and bounded by `|φ q| ≤ M` on `S`, then
`φ(x, y) / (1 + x² + y²) ^ p` is `IntegrableOn` `S`. -/
public theorem integrableOn_problem4163_of_half_lt
    {φ : ℝ × ℝ → ℝ} {M p : ℝ}
    (hφ_cont : ContinuousOn φ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1})
    (hφ_hi : ∀ q ∈ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1}, |φ q| ≤ M)
    (hp : (1 / 2 : ℝ) < p) :
    IntegrableOn (fun q : ℝ × ℝ => φ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p)
      {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1} :=
  Problem4163.integrableOn_of_half_lt hφ_cont hφ_hi hp

/-- Demidovich Problem 4163 (`p ≤ 1 / 2`, non-integrability): if `0 < m ≤ |φ q|` on
`S = {(x, y) | 0 ≤ y ≤ 1}`, then `φ(x, y) / (1 + x² + y²) ^ p` is not `IntegrableOn` `S`. -/
public theorem not_integrableOn_problem4163_of_le_half
    {φ : ℝ × ℝ → ℝ} {m p : ℝ} (hm : 0 < m)
    (hφ_lo : ∀ q ∈ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1}, m ≤ |φ q|)
    (hp : p ≤ (1 / 2 : ℝ)) :
    ¬ IntegrableOn (fun q : ℝ × ℝ => φ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p)
        {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1} :=
  Problem4163.not_integrableOn_of_le_half hm hφ_lo hp

/-- Demidovich Problem 4163 (convergence iff `1 / 2 < p`): for `φ` continuous on
`S = {(x, y) | 0 ≤ y ≤ 1}` with `0 < m ≤ |φ q| ≤ M`,
`IntegrableOn (fun q => φ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p) S ↔ 1 / 2 < p`. -/
public theorem integrableOn_problem4163_iff
    {φ : ℝ × ℝ → ℝ} {m M p : ℝ} (hm : 0 < m)
    (hφ_cont : ContinuousOn φ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1})
    (hφ_lo : ∀ q ∈ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1}, m ≤ |φ q|)
    (hφ_hi : ∀ q ∈ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1}, |φ q| ≤ M) :
    IntegrableOn (fun q : ℝ × ℝ => φ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p)
        {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1} ↔ (1 / 2 : ℝ) < p := by
  constructor
  · intro hint
    by_contra hp
    exact not_integrableOn_problem4163_of_le_half hm hφ_lo (not_lt.mp hp) hint
  · intro hp
    exact integrableOn_problem4163_of_half_lt hφ_cont hφ_hi hp

/-- Demidovich Problem 4163 (`1 / 2 < p`, monotone exhausting-sequence convergence):
for any monotone sequence `Ω_n` of measurable subsets of `S = {q | 0 ≤ q.2 ∧ q.2 ≤ 1}` with
`⋃ n, Ω_n n = S`, `∫ q in Ω_n n, φ q / (1 + q.1² + q.2²)^p` converges to the improper integral
over `S`. -/
public theorem tendsto_integral_exhausting_problem4163
    {φ : ℝ × ℝ → ℝ} {M p : ℝ}
    (hφ_cont : ContinuousOn φ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1})
    (hφ_hi : ∀ q ∈ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1}, |φ q| ≤ M)
    (hp : (1 / 2 : ℝ) < p) {Ω_n : ℕ → Set (ℝ × ℝ)}
    (h_mono : Monotone Ω_n) (h_meas : ∀ n, MeasurableSet (Ω_n n))
    (h_sub : ∀ n, Ω_n n ⊆ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1})
    (h_union : ⋃ n, Ω_n n = {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1}) :
    Tendsto (fun n => ∫ q in Ω_n n, φ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p)
      atTop (nhds (∫ q in {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1}, φ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p)) :=
  Problem4163.tendsto_exhausting_of_half_lt hφ_cont hφ_hi hp h_mono h_meas h_sub h_union

/-- Demidovich Problem 4163 (`p ≤ 1 / 2`, symmetric strip-box exhaustion divergence):
along `Set.Icc (-R) R ×ˢ Set.Icc (0 : ℝ) 1`,
`|∫ q in Set.Icc (-R) R ×ˢ Set.Icc (0 : ℝ) 1, φ q / (1 + q.1² + q.2²)^p| → +∞` as `R → +∞`. -/
public theorem tendsto_strip_box_integral_problem4163_of_le_half
    {φ : ℝ × ℝ → ℝ} {m p : ℝ} (hm : 0 < m)
    (hφ_cont : ContinuousOn φ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1})
    (hφ_lo : ∀ q ∈ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1}, m ≤ |φ q|)
    (hp : p ≤ (1 / 2 : ℝ)) :
    Tendsto
      (fun R : ℝ =>
        |∫ q in Set.Icc (-R) R ×ˢ Set.Icc (0 : ℝ) 1, φ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p|)
      atTop atTop :=
  Problem4163.tendsto_strip_box_of_le_half hm hφ_cont hφ_lo hp

/-- Discrete symmetric strip-box exhaustion divergence for `p ≤ 1 / 2` along
`Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ Set.Icc (0 : ℝ) 1`. -/
public theorem tendsto_strip_box_integral_nat_problem4163_of_le_half
    {φ : ℝ × ℝ → ℝ} {m p : ℝ} (hm : 0 < m)
    (hφ_cont : ContinuousOn φ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1})
    (hφ_lo : ∀ q ∈ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1}, m ≤ |φ q|)
    (hp : p ≤ (1 / 2 : ℝ)) :
    Tendsto
      (fun n : ℕ =>
        |∫ q in Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ Set.Icc (0 : ℝ) 1,
          φ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p|)
      atTop atTop :=
  (tendsto_strip_box_integral_problem4163_of_le_half hm hφ_cont hφ_lo hp).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-! ### Optional `EuclideanSpace ℝ (Fin 2)` Equivalence -/

namespace Problem4163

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

private lemma euc2ToCart_symm_preimage_strip :
    euc2ToCart.symm ⁻¹' {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 1 ∧ v 1 ≤ 1} = strip := by
  ext ⟨x, y⟩
  rcases euc2ToCart_symm_coords x y with ⟨_, h1⟩
  simpa only [Set.mem_preimage, strip, Set.mem_ofPred_eq] using
    show 0 ≤ euc2ToCart.symm (x, y) 1 ∧ euc2ToCart.symm (x, y) 1 ≤ 1 ↔ 0 ≤ y ∧ y ≤ 1 by
      rw [h1]

end Problem4163

/-- `EuclideanSpace ℝ (Fin 2)` equivalence for Demidovich Problem 4163:
`IntegrableOn (fun v => φ v / (1 + ‖v‖ ^ 2) ^ p) {v | 0 ≤ v 1 ∧ v 1 ≤ 1} ↔ 1 / 2 < p`. -/
public theorem integrableOn_problem4163_euclidean_iff
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {m M p : ℝ} (hm : 0 < m)
    (hφ_cont : ContinuousOn φ {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 1 ∧ v 1 ≤ 1})
    (hφ_lo : ∀ v ∈ {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 1 ∧ v 1 ≤ 1}, m ≤ |φ v|)
    (hφ_hi : ∀ v ∈ {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 1 ∧ v 1 ≤ 1}, |φ v| ≤ M) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 2) => φ v / (1 + ‖v‖ ^ 2) ^ p)
        {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 1 ∧ v 1 ≤ 1} ↔ (1 / 2 : ℝ) < p := by
  let ψ : ℝ × ℝ → ℝ := φ ∘ Problem4163.euc2ToCart.symm
  have hψ_cont : ContinuousOn ψ Problem4163.strip := by
    refine hφ_cont.comp Problem4163.continuous_euc2ToCart_symm.continuousOn (fun q hq => ?_)
    rwa [← Problem4163.euc2ToCart_symm_preimage_strip] at hq
  have hψ_lo : ∀ q ∈ Problem4163.strip, m ≤ |ψ q| := fun q hq =>
    hφ_lo _ (by rwa [← Problem4163.euc2ToCart_symm_preimage_strip] at hq)
  have hψ_hi : ∀ q ∈ Problem4163.strip, |ψ q| ≤ M := fun q hq =>
    hφ_hi _ (by rwa [← Problem4163.euc2ToCart_symm_preimage_strip] at hq)
  have hiff_cart := integrableOn_problem4163_iff (p := p) hm hψ_cont hψ_lo hψ_hi
  have hmp :
      IntegrableOn (fun v : EuclideanSpace ℝ (Fin 2) => φ v / (1 + ‖v‖ ^ 2) ^ p)
          {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 1 ∧ v 1 ≤ 1} ↔
        IntegrableOn (fun q : ℝ × ℝ => ψ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p) Problem4163.strip := by
    have hpre := (Problem4163.mp_euc2ToCart.symm.integrableOn_comp_preimage
      Problem4163.euc2ToCart.symm.measurableEmbedding
      (f := fun v : EuclideanSpace ℝ (Fin 2) => φ v / (1 + ‖v‖ ^ 2) ^ p)
      (s := {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 1 ∧ v 1 ≤ 1})).symm
    have hcongr :
        (fun q : ℝ × ℝ => (fun v : EuclideanSpace ℝ (Fin 2) => φ v / (1 + ‖v‖ ^ 2) ^ p)
          (Problem4163.euc2ToCart.symm q)) =
        fun q : ℝ × ℝ => ψ q / (1 + q.1 ^ 2 + q.2 ^ 2) ^ p := by
      ext ⟨x, y⟩
      rcases Problem4163.euc2ToCart_symm_coords x y with ⟨h0, h1⟩
      dsimp only [ψ, Function.comp_apply]
      rw [Problem4163.norm_sq_euc2, h0, h1, add_assoc]
    rw [Problem4163.euc2ToCart_symm_preimage_strip] at hpre
    simpa only [Function.comp_def, hcongr] using hpre
  exact hmp.trans hiff_cart
