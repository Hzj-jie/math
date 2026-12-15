/-
Problem: Demidovich Problem 4162 (PDF p. 314 / book p. 302 — Improper Double Integrals, §9)
Determine for which real p, q ∈ ℝ the improper double integral
  ∫_{-∞}^{+∞} ∫_{-∞}^{+∞} (dx dy / ((1 + |x|^p)(1 + |y|^q)))
converges and for which it diverges.
Result: Converges (and is Lebesgue integrable over ℝ × ℝ) iff 1 < p ∧ 1 < q, and diverges iff
p ≤ 1 ∨ q ≤ 1.

Lean version: leanprover/lean4:v4.36.0 (Lake 5.0.0)
Mathlib revision: v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/

module

public import Mathlib

set_option linter.style.header false

/-!
# Demidovich Problem 4162 — Convergence of a Product Improper Double Integral on ℝ²

Formalization of the convergence criterion for
`∫_{-∞}^{+∞} ∫_{-∞}^{+∞} 1 / ((1 + |x| ^ p) * (1 + |y| ^ q)) dx dy` (`p, q : ℝ`):
1. Factoring the nonnegative kernel as `g p x * g q y` where `g r x = 1 / (1 + |x| ^ r)`, and using
   even symmetry `|-x| = |x|` via `Measure.measurePreserving_neg`.
2. For `1 < p ∧ 1 < q`: splitting `[0, +∞)` into `[0, 1]` (`≤ 1`) and `(1 / 2, +∞)` (`≤ x ^ (-p)`
   via `integrableOn_Ioi_rpow_of_lt`) yields `Integrable (g p)`, `Integrable.mul_prod` gives 2D
   `Integrable`, and `tendsto_integral_of_dominated_convergence` gives monotone exhausting-sequence
   convergence over `ℝ × ℝ`.
3. For `p ≤ 1 ∨ q ≤ 1`: bounding `g r ≥ 1 / (1 + max 1 (2 ^ r))` on `[1, 2]` and `g p ≥ 1 / (2 x)`
   on `[1, R]` (`p ≤ 1`) gives via even symmetry and `setIntegral_prod_mul` a box lower bound
   `c * Real.log R → +∞` (`c > 0`) on `[-R, R] × [-R, R]`, proving box divergence and
   `¬ Integrable`.
4. Equivalent `EuclideanSpace ℝ (Fin 2)` criterion `integrable_problem4162_euclidean_iff`.

- Lean version: `leanprover/lean4:v4.36.0` (Lake `5.0.0`)
- Mathlib revision: `v4.36.0`
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace Problem4162

/-! ### 1D Kernel, Global Bounds, and Even Symmetry -/

private noncomputable def g (p x : ℝ) : ℝ :=
  1 / (1 + |x| ^ p)

private lemma g_nonneg (p x : ℝ) : 0 ≤ g p x := by
  dsimp only [g]
  have hr : 0 ≤ |x| ^ p := Real.rpow_nonneg (abs_nonneg x) p
  positivity

private lemma g_le_one (p x : ℝ) : g p x ≤ 1 := by
  dsimp only [g]
  have hr : 0 ≤ |x| ^ p := Real.rpow_nonneg (abs_nonneg x) p
  exact div_le_one_of_le₀ (by linarith) (by linarith)

private lemma measurable_g (p : ℝ) : Measurable (g p) :=
  measurable_const.div (measurable_const.add (continuous_abs.measurable.pow_const p))

private lemma g_neg (p x : ℝ) : g p (-x) = g p x := by
  simp only [g, abs_neg]

private lemma integrableOn_g_of_finiteMeasure {s : Set ℝ} (hs : volume s < ⊤) (p : ℝ) :
    IntegrableOn (g p) s := by
  refine (integrableOn_const hs.ne (C := (1 : ℝ))).mono' (measurable_g p).aestronglyMeasurable ?_
  refine ae_of_all _ (fun x => ?_)
  rw [Real.norm_of_nonneg (g_nonneg p x)]
  exact g_le_one p x

private lemma integrableOn_g_Icc (p a b : ℝ) : IntegrableOn (g p) (Set.Icc a b) :=
  integrableOn_g_of_finiteMeasure (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) p

private lemma integral_g_neg_Icc (p a b : ℝ) :
    ∫ x in Set.Icc (-b) (-a), g p x = ∫ x in Set.Icc a b, g p x := by
  have hpre : Neg.neg ⁻¹' Set.Icc a b = Set.Icc (-b) (-a) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc, neg_le, le_neg, and_comm]
  have hmp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (g p) (Set.Icc a b)
  change ∫ x in Neg.neg ⁻¹' Set.Icc a b, g p (-x) = ∫ x in Set.Icc a b, g p x at hmp
  rw [← hpre]
  simpa only [g_neg] using hmp

private lemma integral_g_Icc_symm_ge_two_mul {p A B R : ℝ} (h0A : 0 < A) (hAB : A ≤ B)
    (hBR : B ≤ R) :
    2 * ∫ x in Set.Icc A B, g p x ≤ ∫ x in Set.Icc (-R) R, g p x := by
  have hsubR : Set.Icc (-B) (-A) ⊆ Set.Icc (-R) R :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hsubL : Set.Icc A B ⊆ Set.Icc (-R) R :=
    Set.Icc_subset_Icc (by linarith) hBR
  have hsubU : Set.Icc (-B) (-A) ∪ Set.Icc A B ⊆ Set.Icc (-R) R :=
    Set.union_subset hsubR hsubL
  have hdisj : Disjoint (Set.Icc (-B) (-A)) (Set.Icc A B) :=
    Set.disjoint_left.mpr (fun x hx1 hx2 => by linarith [hx1.2, hx2.1])
  have hintR : IntegrableOn (g p) (Set.Icc (-R) R) := integrableOn_g_Icc p (-R) R
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (-R) R)] g p :=
    ae_of_all _ (fun x => g_nonneg p x)
  calc
    2 * ∫ x in Set.Icc A B, g p x
        = (∫ x in Set.Icc (-B) (-A), g p x) + (∫ x in Set.Icc A B, g p x) := by
          rw [integral_g_neg_Icc]
          ring
    _ = ∫ x in Set.Icc (-B) (-A) ∪ Set.Icc A B, g p x :=
          (setIntegral_union hdisj measurableSet_Icc (integrableOn_g_Icc p (-B) (-A))
            (integrableOn_g_Icc p A B)).symm
    _ ≤ ∫ x in Set.Icc (-R) R, g p x :=
          setIntegral_mono_set hintR hnn (Eventually.of_forall (fun _ hx => hsubU hx))

/-! ### Step 1: 1D and 2D Integrability for `1 < p` and `1 < q` -/

private lemma integrableOn_g_Ici {p : ℝ} (hp : 1 < p) :
    IntegrableOn (g p) (Set.Ici (0 : ℝ)) := by
  have h1 : IntegrableOn (g p) (Set.Icc (0 : ℝ) 1) := integrableOn_g_Icc p 0 1
  have hrpow : IntegrableOn (fun x : ℝ => x ^ (-p)) (Set.Ioi (1 / 2 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  have h2 : IntegrableOn (g p) (Set.Ioi (1 / 2 : ℝ)) := by
    refine hrpow.mono' (measurable_g p).aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono (fun x hx => ?_)
    have hx_pos : 0 < x := lt_trans (by norm_num) hx
    have hxpow_pos : 0 < x ^ p := Real.rpow_pos_of_pos hx_pos p
    rw [Real.norm_of_nonneg (g_nonneg p x)]
    dsimp only [g]
    rw [abs_of_pos hx_pos, Real.rpow_neg hx_pos.le, one_div]
    exact inv_anti₀ hxpow_pos (by linarith)
  have hsub : Set.Ici (0 : ℝ) ⊆ Set.Icc (0 : ℝ) 1 ∪ Set.Ioi (1 / 2 : ℝ) := by
    intro x (hx : 0 ≤ x)
    rcases le_or_gt x 1 with hle | hgt
    · exact Or.inl ⟨hx, hle⟩
    · exact Or.inr (show (1 / 2 : ℝ) < x by linarith)
  exact (integrableOn_union.mpr ⟨h1, h2⟩).mono_set hsub

private lemma integrable_g_of_one_lt {p : ℝ} (hp : 1 < p) : Integrable (g p) := by
  have hIci : IntegrableOn (g p) (Set.Ici (0 : ℝ)) := integrableOn_g_Ici hp
  have hIic : IntegrableOn (g p) (Set.Iic (0 : ℝ)) := by
    have hpre : Neg.neg ⁻¹' Set.Ici (0 : ℝ) = Set.Iic (0 : ℝ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic, neg_nonneg]
    have hcomp := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := g p) (s := Set.Ici (0 : ℝ))).mpr hIci
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun x _ => g_neg p x) measurableSet_Iic
  have huniv : Set.Iic (0 : ℝ) ∪ Set.Ici (0 : ℝ) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true]
    exact le_total x 0
  rw [← integrableOn_univ, ← huniv]
  exact integrableOn_union.mpr ⟨hIic, hIci⟩

private lemma integrable_f_of_one_lt {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    Integrable (fun z : ℝ × ℝ => 1 / ((1 + |z.1| ^ p) * (1 + |z.2| ^ q))) := by
  have hprod := (integrable_g_of_one_lt hp).mul_prod (integrable_g_of_one_lt hq)
  refine hprod.congr (ae_of_all _ (fun z => ?_))
  dsimp only [g]
  rw [one_div_mul_one_div]

/-! ### Step 2: Exhausting-Sequence Convergence for `1 < p` and `1 < q` -/

private lemma tendsto_exhausting_of_one_lt {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    {Ω_n : ℕ → Set (ℝ × ℝ)} (h_mono : Monotone Ω_n) (h_meas : ∀ n, MeasurableSet (Ω_n n))
    (h_union : ⋃ n, Ω_n n = Set.univ) :
    Tendsto (fun n => ∫ z in Ω_n n, 1 / ((1 + |z.1| ^ p) * (1 + |z.2| ^ q)))
      atTop (nhds (∫ z : ℝ × ℝ, 1 / ((1 + |z.1| ^ p) * (1 + |z.2| ^ q)))) := by
  let f : ℝ × ℝ → ℝ := fun z => 1 / ((1 + |z.1| ^ p) * (1 + |z.2| ^ q))
  have hf_int : Integrable f := integrable_f_of_one_lt hp hq
  have hF_meas : ∀ n, AEStronglyMeasurable ((Ω_n n).indicator f) volume :=
    fun n => hf_int.aestronglyMeasurable.indicator (h_meas n)
  have hF_bound : ∀ n, ∀ᵐ z, ‖(Ω_n n).indicator f z‖ ≤ ‖f z‖ :=
    fun n => ae_of_all _ (fun z => norm_indicator_le_norm_self f z)
  have hF_lim : ∀ᵐ z, Tendsto (fun n => (Ω_n n).indicator f z) atTop (nhds (f z)) := by
    refine ae_of_all _ (fun z => ?_)
    have hzU : z ∈ ⋃ n, Ω_n n := h_union ▸ Set.mem_univ z
    rcases Set.mem_iUnion.mp hzU with ⟨N, hN⟩
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
    exact (Set.indicator_of_mem (h_mono hn hN) f).symm
  have hdct := tendsto_integral_of_dominated_convergence (fun z => ‖f z‖) hF_meas hf_int.norm
    hF_bound hF_lim
  have hcongr_n : ∀ n, (∫ z, (Ω_n n).indicator f z) = ∫ z in Ω_n n, f z :=
    fun n => integral_indicator (h_meas n)
  simpa only [hcongr_n] using hdct

/-! ### Step 3: 1D Lower Bounds and Box Exhaustion Divergence (`p ≤ 1 ∨ q ≤ 1`) -/

private lemma integral_g_symm_pos_lower_bound (r : ℝ) {R : ℝ} (hR : 2 ≤ R) :
    2 / (1 + max (1 : ℝ) ((2 : ℝ) ^ r)) ≤ ∫ x in Set.Icc (-R) R, g r x := by
  let c : ℝ := 1 / (1 + max (1 : ℝ) ((2 : ℝ) ^ r))
  have h2r : 0 ≤ max (1 : ℝ) ((2 : ℝ) ^ r) := le_max_of_le_left zero_le_one
  have hc_pos : 0 < c := by positivity
  have hI12 : c ≤ ∫ x in Set.Icc (1 : ℝ) 2, g r x := by
    have hconst : IntegrableOn (fun _ : ℝ => c) (Set.Icc (1 : ℝ) 2) :=
      integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have hmono : ∫ _x in Set.Icc (1 : ℝ) 2, c ≤ ∫ x in Set.Icc (1 : ℝ) 2, g r x := by
      refine setIntegral_mono_on hconst (integrableOn_g_Icc r 1 2) measurableSet_Icc ?_
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
      have hrpow_le : |x| ^ r ≤ max (1 : ℝ) ((2 : ℝ) ^ r) := by
        rw [abs_of_pos hx_pos]
        by_cases hr0 : 0 ≤ r
        · exact (Real.rpow_le_rpow hx_pos.le hx.2 hr0).trans (le_max_right (1 : ℝ) _)
        · exact (Real.rpow_le_one_of_one_le_of_nonpos hx.1 (le_of_not_ge hr0)).trans
            (le_max_left _ _)
      have hr_nn : 0 ≤ |x| ^ r := Real.rpow_nonneg (abs_nonneg x) r
      dsimp only [c, g]
      exact one_div_le_one_div_of_le (by linarith [hr_nn]) (by linarith)
    have hval : ∫ _x in Set.Icc (1 : ℝ) 2, c = c := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    linarith
  have htwo := integral_g_Icc_symm_ge_two_mul (p := r) zero_lt_one (by norm_num) hR
  calc
    2 / (1 + max (1 : ℝ) ((2 : ℝ) ^ r)) = 2 * c := by dsimp only [c]; ring
    _ ≤ 2 * ∫ x in Set.Icc (1 : ℝ) 2, g r x := by linarith
    _ ≤ ∫ x in Set.Icc (-R) R, g r x := htwo

private lemma integral_g_symm_log_lower_bound {p : ℝ} (hp : p ≤ 1) {R : ℝ} (hR : 1 ≤ R) :
    Real.log R ≤ ∫ x in Set.Icc (-R) R, g p x := by
  have hinv_int : IntegrableOn (fun x : ℝ => (2 * x)⁻¹) (Set.Icc (1 : ℝ) R) := by
    have hcont : ContinuousOn (fun x : ℝ => (2 * x)⁻¹) (Set.Icc (1 : ℝ) R) :=
      ContinuousOn.inv₀ (by fun_prop) (fun x hx => by linarith [hx.1])
    exact hcont.integrableOn_Icc
  have hmono : ∫ x in Set.Icc (1 : ℝ) R, (2 * x)⁻¹ ≤ ∫ x in Set.Icc (1 : ℝ) R, g p x := by
    refine setIntegral_mono_on hinv_int (integrableOn_g_Icc p 1 R) measurableSet_Icc ?_
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    have hrpow : |x| ^ p ≤ x := by
      rw [abs_of_pos hx_pos]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.1 hp
    dsimp only [g]
    rw [one_div]
    have h_nn : 0 ≤ |x| ^ p := Real.rpow_nonneg (abs_nonneg x) p
    exact inv_anti₀ (by linarith [h_nn]) (by linarith [hx.1, hrpow])
  have hlog : ∫ x in Set.Icc (1 : ℝ) R, (2 * x)⁻¹ = (1 / 2 : ℝ) * Real.log R := by
    have h0 : (0 : ℝ) ∉ Set.uIcc 1 R := by
      rw [Set.uIcc_of_le hR]
      intro hx
      linarith [hx.1]
    have hcongr : (fun x : ℝ => (2 * x)⁻¹) = fun x : ℝ => (1 / 2 : ℝ) * x⁻¹ := by
      ext x
      ring
    rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR,
      intervalIntegral.integral_const_mul, integral_inv h0, div_one]
  have htwo := integral_g_Icc_symm_ge_two_mul (p := p) zero_lt_one hR le_rfl
  calc
    Real.log R = 2 * ((1 / 2 : ℝ) * Real.log R) := by ring
    _ = 2 * ∫ x in Set.Icc (1 : ℝ) R, (2 * x)⁻¹ := by rw [hlog]
    _ ≤ 2 * ∫ x in Set.Icc (1 : ℝ) R, g p x := by linarith
    _ ≤ ∫ x in Set.Icc (-R) R, g p x := htwo

private lemma box_lower_bound_of_le_one {p q : ℝ} (h : p ≤ 1 ∨ q ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {R : ℝ}, 2 ≤ R →
      c * Real.log R ≤
        ∫ z in Set.Icc (-R) R ×ˢ Set.Icc (-R) R, 1 / ((1 + |z.1| ^ p) * (1 + |z.2| ^ q)) := by
  have hprod_eq : ∀ R : ℝ,
      (∫ z in Set.Icc (-R) R ×ˢ Set.Icc (-R) R, 1 / ((1 + |z.1| ^ p) * (1 + |z.2| ^ q))) =
        (∫ x in Set.Icc (-R) R, g p x) * ∫ y in Set.Icc (-R) R, g q y := by
    intro R
    have hcongr : (fun z : ℝ × ℝ => 1 / ((1 + |z.1| ^ p) * (1 + |z.2| ^ q))) =
        fun z : ℝ × ℝ => g p z.1 * g q z.2 := by
      ext z
      dsimp only [g]
      rw [one_div_mul_one_div]
    rw [hcongr]
    exact setIntegral_prod_mul (μ := volume) (ν := volume)
      (g p) (g q) (Set.Icc (-R) R) (Set.Icc (-R) R)
  rcases h with hp | hq
  · refine ⟨2 / (1 + max (1 : ℝ) ((2 : ℝ) ^ q)), by positivity, fun {R} hR => ?_⟩
    have hR1 : 1 ≤ R := by linarith
    have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR1
    have h1 := integral_g_symm_log_lower_bound hp hR1
    have h2 := integral_g_symm_pos_lower_bound q hR
    rw [hprod_eq R]
    calc
      (2 / (1 + max (1 : ℝ) ((2 : ℝ) ^ q))) * Real.log R
          = Real.log R * (2 / (1 + max (1 : ℝ) ((2 : ℝ) ^ q))) := by ring
      _ ≤ (∫ x in Set.Icc (-R) R, g p x) * (∫ y in Set.Icc (-R) R, g q y) :=
            mul_le_mul h1 h2 (by positivity) (hlog_nn.trans h1)
  · refine ⟨2 / (1 + max (1 : ℝ) ((2 : ℝ) ^ p)), by positivity, fun {R} hR => ?_⟩
    have hR1 : 1 ≤ R := by linarith
    have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR1
    have h1 := integral_g_symm_pos_lower_bound p hR
    have h2 := integral_g_symm_log_lower_bound hq hR1
    rw [hprod_eq R]
    have hpos : 0 < 2 / (1 + max (1 : ℝ) ((2 : ℝ) ^ p)) := by positivity
    exact mul_le_mul h1 h2 hlog_nn (by linarith)

private lemma tendsto_box_of_le_one {p q : ℝ} (h : p ≤ 1 ∨ q ≤ 1) :
    Tendsto
      (fun R : ℝ =>
        ∫ z in Set.Icc (-R) R ×ˢ Set.Icc (-R) R, 1 / ((1 + |z.1| ^ p) * (1 + |z.2| ^ q)))
      atTop atTop := by
  rcases box_lower_bound_of_le_one h with ⟨c, hc, hbound⟩
  have hlog : Tendsto (fun R : ℝ => c * Real.log R) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hc
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨2, fun R hR => hbound hR⟩) hlog

private lemma not_integrable_of_le_one {p q : ℝ} (h : p ≤ 1 ∨ q ≤ 1) :
    ¬ Integrable (fun z : ℝ × ℝ => 1 / ((1 + |z.1| ^ p) * (1 + |z.2| ^ q))) := by
  intro hint
  let f : ℝ × ℝ → ℝ := fun z => 1 / ((1 + |z.1| ^ p) * (1 + |z.2| ^ q))
  rcases box_lower_bound_of_le_one h with ⟨c, hc, hbound⟩
  let R : ℝ := max 2 (Real.exp ((∫ z, f z) / c + 1))
  have hR2 : 2 ≤ R := le_max_left 2 _
  have hRexp : Real.exp ((∫ z, f z) / c + 1) ≤ R := le_max_right 2 _
  have hlog_ge : (∫ z, f z) / c + 1 ≤ Real.log R := by
    calc
      (∫ z, f z) / c + 1 = Real.log (Real.exp ((∫ z, f z) / c + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log R := Real.log_le_log (Real.exp_pos _) hRexp
  have hlow : (∫ z, f z) + c ≤ ∫ z in Set.Icc (-R) R ×ˢ Set.Icc (-R) R, f z := by
    have hmul : (∫ z, f z) + c ≤ c * Real.log R := by
      have := mul_le_mul_of_nonneg_left hlog_ge hc.le
      have hcalc : c * ((∫ z, f z) / c + 1) = (∫ z, f z) + c := by
        field_simp [hc.ne']
      linarith
    exact hmul.trans (hbound hR2)
  have hf_nn : 0 ≤ᵐ[volume] f := ae_of_all _ (fun z => by
    have hp1 : 0 ≤ 1 + |z.1| ^ p := by linarith [Real.rpow_nonneg (abs_nonneg z.1) p]
    have hq1 : 0 ≤ 1 + |z.2| ^ q := by linarith [Real.rpow_nonneg (abs_nonneg z.2) q]
    positivity)
  have hle_univ : ∫ z in Set.Icc (-R) R ×ˢ Set.Icc (-R) R, f z ≤ ∫ z, f z := by
    calc
      ∫ z in Set.Icc (-R) R ×ˢ Set.Icc (-R) R, f z
          ≤ ∫ z in Set.univ, f z :=
            setIntegral_mono_set hint.integrableOn (ae_restrict_of_ae hf_nn)
              (Eventually.of_forall (fun _ _ => Set.mem_univ _))
      _ = ∫ z, f z := MeasureTheory.setIntegral_univ
  linarith

end Problem4162

/-! ### Public Theorems (Primary `ℝ × ℝ` Form) -/

/-- Demidovich Problem 4162 (`1 < p ∧ 1 < q`, global integrability on `ℝ × ℝ`):
`1 / ((1 + |x| ^ p) * (1 + |y| ^ q))` is Lebesgue `Integrable` on `ℝ × ℝ`. -/
public theorem integrable_problem4162_of_one_lt {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    Integrable (fun z : ℝ × ℝ => 1 / ((1 + |z.1| ^ p) * (1 + |z.2| ^ q))) :=
  Problem4162.integrable_f_of_one_lt hp hq

/-- Demidovich Problem 4162 (`p ≤ 1 ∨ q ≤ 1`, non-integrability on `ℝ × ℝ`):
`1 / ((1 + |x| ^ p) * (1 + |y| ^ q))` is not `Integrable` on `ℝ × ℝ`. -/
public theorem not_integrable_problem4162_of_le_one {p q : ℝ} (h : p ≤ 1 ∨ q ≤ 1) :
    ¬ Integrable (fun z : ℝ × ℝ => 1 / ((1 + |z.1| ^ p) * (1 + |z.2| ^ q))) :=
  Problem4162.not_integrable_of_le_one h

/-- Demidovich Problem 4162 (`Integrable` characterization):
`Integrable (fun z : ℝ × ℝ => 1 / ((1 + |z.1| ^ p) * (1 + |z.2| ^ q))) ↔ 1 < p ∧ 1 < q`. -/
public theorem integrable_problem4162_iff (p q : ℝ) :
    Integrable (fun z : ℝ × ℝ => 1 / ((1 + |z.1| ^ p) * (1 + |z.2| ^ q))) ↔ 1 < p ∧ 1 < q := by
  constructor
  · intro hint
    by_contra h
    rw [not_and_or] at h
    rcases h with hp | hq
    · exact not_integrable_problem4162_of_le_one (Or.inl (not_lt.mp hp)) hint
    · exact not_integrable_problem4162_of_le_one (Or.inr (not_lt.mp hq)) hint
  · rintro ⟨hp, hq⟩
    exact integrable_problem4162_of_one_lt hp hq

/-- Demidovich Problem 4162 (`1 < p ∧ 1 < q`, monotone exhausting-sequence convergence):
for any monotone sequence `Ω_n : ℕ → Set (ℝ × ℝ)` of measurable sets with `⋃ n, Ω_n n = Set.univ`,
`∫ z in Ω_n n, 1 / ((1 + |z.1| ^ p) * (1 + |z.2| ^ q))` converges to the full `ℝ × ℝ` integral. -/
public theorem tendsto_integral_exhausting_problem4162 {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    {Ω_n : ℕ → Set (ℝ × ℝ)} (h_mono : Monotone Ω_n) (h_meas : ∀ n, MeasurableSet (Ω_n n))
    (h_union : ⋃ n, Ω_n n = Set.univ) :
    Tendsto (fun n => ∫ z in Ω_n n, 1 / ((1 + |z.1| ^ p) * (1 + |z.2| ^ q)))
      atTop (nhds (∫ z : ℝ × ℝ, 1 / ((1 + |z.1| ^ p) * (1 + |z.2| ^ q)))) :=
  Problem4162.tendsto_exhausting_of_one_lt hp hq h_mono h_meas h_union

/-- Demidovich Problem 4162 (`p ≤ 1 ∨ q ≤ 1`, symmetric box exhaustion divergence):
along `Set.Icc (-R) R ×ˢ Set.Icc (-R) R`, the integral diverges to `+∞` as `R → +∞`. -/
public theorem tendsto_box_integral_problem4162_of_le_one {p q : ℝ} (h : p ≤ 1 ∨ q ≤ 1) :
    Tendsto
      (fun R : ℝ =>
        ∫ z in Set.Icc (-R) R ×ˢ Set.Icc (-R) R, 1 / ((1 + |z.1| ^ p) * (1 + |z.2| ^ q)))
      atTop atTop :=
  Problem4162.tendsto_box_of_le_one h

/-- Discrete symmetric box exhaustion divergence along
`Set.Icc (-(n + 1)) (n + 1) ×ˢ Set.Icc (-(n + 1)) (n + 1)`. -/
public theorem tendsto_box_integral_nat_problem4162_of_le_one {p q : ℝ} (h : p ≤ 1 ∨ q ≤ 1) :
    Tendsto
      (fun n : ℕ =>
        ∫ z in Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1),
          1 / ((1 + |z.1| ^ p) * (1 + |z.2| ^ q)))
      atTop atTop :=
  (tendsto_box_integral_problem4162_of_le_one h).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-! ### Optional `EuclideanSpace ℝ (Fin 2)` Equivalence -/

namespace Problem4162

private noncomputable def euc2ToCart : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma mp_euc2ToCart : MeasurePreserving euc2ToCart volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma euc2ToCart_symm_coords (x y : ℝ) :
    euc2ToCart.symm (x, y) 0 = x ∧ euc2ToCart.symm (x, y) 1 = y := by
  have h : euc2ToCart (euc2ToCart.symm (x, y)) = (x, y) := euc2ToCart.apply_symm_apply (x, y)
  rcases Prod.ext_iff.mp h with ⟨h0, h1⟩
  exact ⟨h0, h1⟩

end Problem4162

/-- `EuclideanSpace ℝ (Fin 2)` equivalence for Demidovich Problem 4162:
`Integrable (fun v : EuclideanSpace ℝ (Fin 2) => 1 / ((1 + |v 0| ^ p) * (1 + |v 1| ^ q))) ↔`
`1 < p ∧ 1 < q`. -/
public theorem integrable_problem4162_euclidean_iff (p q : ℝ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 2) => 1 / ((1 + |v 0| ^ p) * (1 + |v 1| ^ q))) ↔
      1 < p ∧ 1 < q := by
  have hcomp := (Problem4162.mp_euc2ToCart.symm.integrable_comp_emb
    Problem4162.euc2ToCart.symm.measurableEmbedding
    (g := fun v : EuclideanSpace ℝ (Fin 2) => 1 / ((1 + |v 0| ^ p) * (1 + |v 1| ^ q)))).symm
  have hcongr : (fun z : ℝ × ℝ =>
      1 / ((1 + |Problem4162.euc2ToCart.symm z 0| ^ p) *
        (1 + |Problem4162.euc2ToCart.symm z 1| ^ q))) =
      fun z : ℝ × ℝ => 1 / ((1 + |z.1| ^ p) * (1 + |z.2| ^ q)) := by
    ext ⟨x, y⟩
    rcases Problem4162.euc2ToCart_symm_coords x y with ⟨h0, h1⟩
    rw [h0, h1]
  simpa only [Function.comp_def, hcongr, integrable_problem4162_iff] using hcomp
