/-
Problem: Demidovich Problem 4164 (PDF p. 314 / book p. 302 — Improper Double Integrals, §9)
For real p > 0, q > 0, determine convergence vs. divergence of
  ∬_{|x| + |y| ≥ 1} (1 / (|x|^p + |y|^q)) dx dy
on D = {(x, y) : ℝ × ℝ | 1 ≤ |x| + |y|}.
Result: Converges (is Lebesgue integrable over D) iff 1 / p + 1 / q < 1,
and diverges iff 1 / p + 1 / q ≥ 1.

Lean version: leanprover/lean4:v4.36.0 (Lake 5.0.0)
Mathlib revision: v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/

module

public import Mathlib

set_option linter.style.header false

/-!
# Demidovich Problem 4164 — Improper Double Integral on `{|x| + |y| ≥ 1}`

Formalization of the convergence criterion for
`∬_{|x| + |y| ≥ 1} (1 / (|x| ^ p + |y| ^ q)) dx dy` (`p > 0`, `q > 0`) on
`D = {z : ℝ × ℝ | 1 ≤ |z.1| + |z.2|}`:
1. **4-quadrant symmetry**: the integrand is continuous, strictly positive, and even in `x` and
   `y`; dropping the measure-zero coordinate axes reduces `D` to `4` copies of the open first
   quadrant `D₁ = {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ 1 ≤ z.1 + z.2}`.
2. **Level-set domain sandwich**: for `E(c) = {z | 0 < z.1 ∧ 0 < z.2 ∧ c ≤ z.1 ^ p + z.2 ^ q}`,
   `r_min = min ((1 / 2) ^ p) ((1 / 2) ^ q) > 0`, and `r_max = 2`, we prove
   `E(2) ⊆ D₁ ⊆ E(r_min)` via contrapositive (`x + y < 1 ⇒ x ^ p + y ^ q < 2`) and
   pigeonhole (`1 ≤ x + y ⇒ 1 / 2 ≤ x ∨ 1 / 2 ≤ y`).
3. **Generalized polar coordinates**: the smooth diffeomorphism
   `T(r, θ) = (r ^ (1 / p) * cos θ ^ (2 / p), r ^ (1 / q) * sin θ ^ (2 / q))` maps
   `(c, ∞) × (0, π / 2)` onto `E_open(c) = {z | 0 < z.1 ∧ 0 < z.2 ∧ c < z.1 ^ p + z.2 ^ q}`
   (which equals `E(c)` almost everywhere), with `x ^ p + y ^ q = r` and positive Jacobian
   `det J_T(r, θ) = (2 / (p * q)) * r ^ (1 / p + 1 / q - 1) * cos θ ^ (2 / p - 1) *`
   `sin θ ^ (2 / q - 1)`, factoring the integral over `E(c)` into
   `(2 / (p * q)) * F(2 / p - 1, 2 / q - 1) * ∫ r in Ioi c, r ^ (1 / p + 1 / q - 2)`.
4. **Angular factor `0 < F(u, v) < ∞` (`u, v > -1`)**: positivity from continuity/positivity on
   `(0, π / 2)`, and finiteness via the two-step integration-by-parts recurrence on compact
   `[s, π / 2 - t] ⊂ (0, π / 2)` using `1 = cos² + sin²` and taking `s, t → 0⁺` to reduce
   `F(u, v)` to the proper integral `F(u + 2, v + 2)`.
5. **Radial factor & exhaustions**: `∫ r in Ioi c, r ^ (1 / p + 1 / q - 2)` converges iff
   `1 / p + 1 / q < 1` and diverges iff `1 / p + 1 / q ≥ 1`, yielding the `IntegrableOn`
   characterization (on `ℝ × ℝ` and `EuclideanSpace ℝ (Fin 2)`), monotone exhausting-sequence
   convergence (`1 / p + 1 / q < 1`), and explicit exhausting-sequence divergence to `+∞`
   (`1 / p + 1 / q ≥ 1`).

- Lean version: `leanprover/lean4:v4.36.0` (Lake `5.0.0`)
- Mathlib revision: `v4.36.0`
-/

open MeasureTheory Set Filter Real
open scoped ENNReal

namespace Problem4164

/-! ### Step 1: Domains, Integrand Regularity, Axes Nullity, and 4-Quadrant Symmetry -/

private def D : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | 1 ≤ |z.1| + |z.2|}

private def D₁ : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ 1 ≤ z.1 + z.2}

private def D_nz : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ 1 ≤ |z.1| + |z.2|}

private noncomputable def integrand (p q : ℝ) (z : ℝ × ℝ) : ℝ :=
  1 / (|z.1| ^ p + |z.2| ^ q)

private lemma isClosed_D : IsClosed D :=
  isClosed_le continuous_const
    ((continuous_abs.comp continuous_fst).add (continuous_abs.comp continuous_snd))

private lemma measurableSet_D : MeasurableSet D :=
  isClosed_D.measurableSet

private lemma measurableSet_D₁ : MeasurableSet D₁ := by
  have h1 : MeasurableSet {z : ℝ × ℝ | 0 < z.1} :=
    (isOpen_lt continuous_const continuous_fst).measurableSet
  have h2 : MeasurableSet {z : ℝ × ℝ | 0 < z.2} :=
    (isOpen_lt continuous_const continuous_snd).measurableSet
  have h3 : MeasurableSet {z : ℝ × ℝ | 1 ≤ z.1 + z.2} :=
    (isClosed_le continuous_const (continuous_fst.add continuous_snd)).measurableSet
  simpa only [D₁, Set.ofPred_and] using h1.inter (h2.inter h3)

private lemma denom_pos (p q : ℝ) {z : ℝ × ℝ} (hz : z ∈ D) :
    0 < |z.1| ^ p + |z.2| ^ q := by
  have hx0 : 0 ≤ |z.1| ^ p := rpow_nonneg (abs_nonneg z.1) p
  have hy0 : 0 ≤ |z.2| ^ q := rpow_nonneg (abs_nonneg z.2) q
  by_cases hx : 0 < |z.1|
  · exact add_pos_of_pos_of_nonneg (rpow_pos_of_pos hx p) hy0
  · have hx_eq : |z.1| = 0 := le_antisymm (not_lt.mp hx) (abs_nonneg z.1)
    have hy : 0 < |z.2| := by
      have : 1 ≤ |z.1| + |z.2| := hz
      linarith
    exact add_pos_of_nonneg_of_pos hx0 (rpow_pos_of_pos hy q)

private lemma integrand_pos (p q : ℝ) {z : ℝ × ℝ} (hz : z ∈ D) :
    0 < integrand p q z :=
  one_div_pos.mpr (denom_pos p q hz)

private lemma integrand_nonneg (p q : ℝ) (z : ℝ × ℝ) : 0 ≤ integrand p q z :=
  one_div_nonneg.mpr (add_nonneg (rpow_nonneg (abs_nonneg z.1) p) (rpow_nonneg (abs_nonneg z.2) q))

private lemma continuousOn_integrand {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ContinuousOn (integrand p q) D := by
  refine continuousOn_const.div ?_ (fun z hz => (denom_pos p q hz).ne')
  exact Continuous.continuousOn
    (((continuous_abs.comp continuous_fst).rpow_const fun _ => Or.inr hp.le).add
      ((continuous_abs.comp continuous_snd).rpow_const fun _ => Or.inr hq.le))

private lemma integrand_neg_fst (p q : ℝ) (z : ℝ × ℝ) :
    integrand p q (-z.1, z.2) = integrand p q z := by
  simp only [integrand, abs_neg]

private lemma integrand_neg_snd (p q : ℝ) (z : ℝ × ℝ) :
    integrand p q (z.1, -z.2) = integrand p q z := by
  simp only [integrand, abs_neg]

private lemma integrand_neg_both (p q : ℝ) (z : ℝ × ℝ) :
    integrand p q (-z.1, -z.2) = integrand p q z := by
  simp only [integrand, abs_neg]

private lemma volume_axis_fst_eq_zero : volume ({z : ℝ × ℝ | z.1 = 0}) = 0 := by
  have heq : {z : ℝ × ℝ | z.1 = 0} = {(0 : ℝ)} ×ˢ (Set.univ : Set ℝ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
  change (volume.prod volume) {z : ℝ × ℝ | z.1 = 0} = 0
  rw [heq, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma volume_axis_snd_eq_zero : volume ({z : ℝ × ℝ | z.2 = 0}) = 0 := by
  have heq : {z : ℝ × ℝ | z.2 = 0} = (Set.univ : Set ℝ) ×ˢ {(0 : ℝ)} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
  change (volume.prod volume) {z : ℝ × ℝ | z.2 = 0} = 0
  rw [heq, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma D_ae_eq_D_nz : D =ᵐ[volume] D_nz := by
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · have hsub : D \ D_nz ⊆ {z : ℝ × ℝ | z.1 = 0} ∪ {z : ℝ × ℝ | z.2 = 0} := by
      rintro ⟨x, y⟩ ⟨hD, hnot⟩
      by_contra hmem
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hmem
      exact hnot ⟨hmem.1, hmem.2, hD⟩
    have hzero : volume ({z : ℝ × ℝ | z.1 = 0} ∪ {z : ℝ × ℝ | z.2 = 0}) = 0 :=
      measure_union_null volume_axis_fst_eq_zero volume_axis_snd_eq_zero
    exact measure_mono_null hsub hzero
  · have hsub : D_nz ⊆ D := fun _ ⟨_, _, hD⟩ => hD
    rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]

private noncomputable def negFstEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)

private noncomputable def negSndEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)

private noncomputable def negBothEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ)

private lemma negFstEquiv_apply (z : ℝ × ℝ) : negFstEquiv z = (-z.1, z.2) := rfl

private lemma negSndEquiv_apply (z : ℝ × ℝ) : negSndEquiv z = (z.1, -z.2) := rfl

private lemma negBothEquiv_apply (z : ℝ × ℝ) : negBothEquiv z = (-z.1, -z.2) := rfl

private lemma mp_negFstEquiv : MeasurePreserving negFstEquiv volume volume :=
  (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)

private lemma mp_negSndEquiv : MeasurePreserving negSndEquiv volume volume :=
  (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

private lemma mp_negBothEquiv : MeasurePreserving negBothEquiv volume volume :=
  (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)

private lemma lintegral_D_inter_eq_four_mul_D₁_inter (p q : ℝ) {S : Set (ℝ × ℝ)}
    (hS_meas : MeasurableSet S)
    (hS_fst : ∀ z, z ∈ S → (-z.1, z.2) ∈ S)
    (hS_snd : ∀ z, z ∈ S → (z.1, -z.2) ∈ S) :
    (∫⁻ z in D ∩ S, ENNReal.ofReal (integrand p q z)) =
      4 * ∫⁻ z in D₁ ∩ S, ENNReal.ofReal (integrand p q z) := by
  let Qpp : Set (ℝ × ℝ) := D₁ ∩ S
  let Qnp : Set (ℝ × ℝ) := negFstEquiv ⁻¹' Qpp
  let Qpn : Set (ℝ × ℝ) := negSndEquiv ⁻¹' Qpp
  let Qnn : Set (ℝ × ℝ) := negBothEquiv ⁻¹' Qpp
  have hQpp_meas : MeasurableSet Qpp := measurableSet_D₁.inter hS_meas
  have hQnp_meas : MeasurableSet Qnp := negFstEquiv.measurable hQpp_meas
  have hQpn_meas : MeasurableSet Qpn := negSndEquiv.measurable hQpp_meas
  have hQnn_meas : MeasurableSet Qnn := negBothEquiv.measurable hQpp_meas
  have hpart : D_nz ∩ S = (Qpp ∪ Qnp) ∪ (Qpn ∪ Qnn) := by
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, D_nz, D₁, Qpp, Qnp, Qpn, Qnn, Set.mem_union,
      Set.mem_preimage, negFstEquiv_apply, negSndEquiv_apply, negBothEquiv_apply, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx0, hy0, hD⟩, hzS⟩
      rcases lt_or_gt_of_ne hx0 with hxn | hxp <;> rcases lt_or_gt_of_ne hy0 with hyn | hyp
      · right; right
        refine ⟨⟨by linarith, by linarith, ?_⟩, hS_snd (-x, y) (hS_fst (x, y) hzS)⟩
        simpa only [abs_of_neg hxn, abs_of_neg hyn] using hD
      · left; right
        refine ⟨⟨by linarith, hyp, ?_⟩, hS_fst (x, y) hzS⟩
        simpa only [abs_of_neg hxn, abs_of_pos hyp] using hD
      · right; left
        refine ⟨⟨hxp, by linarith, ?_⟩, hS_snd (x, y) hzS⟩
        simpa only [abs_of_pos hxp, abs_of_neg hyn] using hD
      · left; left
        refine ⟨⟨hxp, hyp, ?_⟩, hzS⟩
        simpa only [abs_of_pos hxp, abs_of_pos hyp] using hD
    · rintro ((⟨⟨hxp, hyp, hD⟩, hzS⟩ | ⟨⟨hxn, hyp, hD⟩, hzS⟩) |
          (⟨⟨hxp, hyn, hD⟩, hzS⟩ | ⟨⟨hxn, hyn, hD⟩, hzS⟩))
      · refine ⟨⟨hxp.ne', hyp.ne', ?_⟩, hzS⟩
        simpa only [abs_of_pos hxp, abs_of_pos hyp] using hD
      · have hxn' : x < 0 := by linarith
        refine ⟨⟨hxn'.ne, hyp.ne', ?_⟩, ?_⟩
        · simpa only [abs_of_neg hxn', abs_of_pos hyp] using hD
        · simpa only [neg_neg] using hS_fst (-x, y) hzS
      · have hyn' : y < 0 := by linarith
        refine ⟨⟨hxp.ne', hyn'.ne, ?_⟩, ?_⟩
        · simpa only [abs_of_pos hxp, abs_of_neg hyn'] using hD
        · simpa only [neg_neg] using hS_snd (x, -y) hzS
      · have hxn' : x < 0 := by linarith
        have hyn' : y < 0 := by linarith
        refine ⟨⟨hxn'.ne, hyn'.ne, ?_⟩, ?_⟩
        · simpa only [abs_of_neg hxn', abs_of_neg hyn'] using hD
        · have h1 := hS_fst (-x, -y) hzS
          have h2 := hS_snd (-(-x), -y) h1
          simpa only [neg_neg] using h2
  have hd1 : Disjoint Qpp Qnp := Set.disjoint_left.mpr (fun z h1 h2 => by
    have hx1 : 0 < z.1 := h1.1.1
    have hx2 : 0 < -z.1 := h2.1.1
    linarith)
  have hd2 : Disjoint Qpn Qnn := Set.disjoint_left.mpr (fun z h1 h2 => by
    have hx1 : 0 < z.1 := h1.1.1
    have hx2 : 0 < -z.1 := h2.1.1
    linarith)
  have hd3 : Disjoint (Qpp ∪ Qnp) (Qpn ∪ Qnn) := Set.disjoint_left.mpr (fun z h1 h2 => by
    have hy1 : 0 < z.2 := by
      rcases h1 with h | h <;> exact h.1.2.1
    have hy2 : 0 < -z.2 := by
      rcases h2 with h | h <;> exact h.1.2.1
    linarith)
  have heq_np :
      (∫⁻ z in Qnp, ENNReal.ofReal (integrand p q z)) =
        ∫⁻ z in Qpp, ENNReal.ofReal (integrand p q z) := by
    have hmp := (mp_negFstEquiv.setLIntegral_comp_preimage_emb
      negFstEquiv.measurableEmbedding (fun z => ENNReal.ofReal (integrand p q z)) Qpp).symm
    have hfun : (fun z => ENNReal.ofReal (integrand p q (negFstEquiv z))) =
        fun z => ENNReal.ofReal (integrand p q z) := by
      ext z
      rw [negFstEquiv_apply, integrand_neg_fst]
    rw [hfun] at hmp
    exact hmp.symm
  have heq_pn :
      (∫⁻ z in Qpn, ENNReal.ofReal (integrand p q z)) =
        ∫⁻ z in Qpp, ENNReal.ofReal (integrand p q z) := by
    have hmp := (mp_negSndEquiv.setLIntegral_comp_preimage_emb
      negSndEquiv.measurableEmbedding (fun z => ENNReal.ofReal (integrand p q z)) Qpp).symm
    have hfun : (fun z => ENNReal.ofReal (integrand p q (negSndEquiv z))) =
        fun z => ENNReal.ofReal (integrand p q z) := by
      ext z
      rw [negSndEquiv_apply, integrand_neg_snd]
    rw [hfun] at hmp
    exact hmp.symm
  have heq_nn :
      (∫⁻ z in Qnn, ENNReal.ofReal (integrand p q z)) =
        ∫⁻ z in Qpp, ENNReal.ofReal (integrand p q z) := by
    have hmp := (mp_negBothEquiv.setLIntegral_comp_preimage_emb
      negBothEquiv.measurableEmbedding (fun z => ENNReal.ofReal (integrand p q z)) Qpp).symm
    have hfun : (fun z => ENNReal.ofReal (integrand p q (negBothEquiv z))) =
        fun z => ENNReal.ofReal (integrand p q z) := by
      ext z
      rw [negBothEquiv_apply, integrand_neg_both]
    rw [hfun] at hmp
    exact hmp.symm
  have hae : (D ∩ S : Set (ℝ × ℝ)) =ᵐ[volume] D_nz ∩ S := D_ae_eq_D_nz.inter EventuallyEqSet.rfl
  rw [setLIntegral_congr hae, hpart]
  rw [Measure.restrict_union hd3 (hQpn_meas.union hQnn_meas), lintegral_add_measure]
  rw [Measure.restrict_union hd1 hQnp_meas, lintegral_add_measure]
  rw [Measure.restrict_union hd2 hQnn_meas, lintegral_add_measure]
  rw [heq_np, heq_pn, heq_nn]
  ring

private lemma lintegral_D_eq_four_mul_D₁ (p q : ℝ) :
    (∫⁻ z in D, ENNReal.ofReal (integrand p q z)) =
      4 * ∫⁻ z in D₁, ENNReal.ofReal (integrand p q z) := by
  have h := lintegral_D_inter_eq_four_mul_D₁_inter p q (S := Set.univ) MeasurableSet.univ
    (fun _ _ => trivial) (fun _ _ => trivial)
  simpa only [Set.inter_univ] using h

private lemma integrableOn_D_iff_lintegral_lt_top {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (integrand p q) D ↔ (∫⁻ z in D₁, ENNReal.ofReal (integrand p q z)) < ⊤ := by
  have hmeas : AEStronglyMeasurable (integrand p q) (volume.restrict D) :=
    (continuousOn_integrand hp hq).aestronglyMeasurable measurableSet_D
  have hnorm :
      (∫⁻ z in D, ENNReal.ofReal ‖integrand p q z‖) =
        ∫⁻ z in D, ENNReal.ofReal (integrand p q z) := by
    refine setLIntegral_congr_fun measurableSet_D (fun z _ => ?_)
    rw [Real.norm_of_nonneg (integrand_nonneg p q z)]
  constructor
  · intro hint
    have hfin := (hasFiniteIntegral_iff_norm _).mp hint.hasFiniteIntegral
    rw [hnorm, lintegral_D_eq_four_mul_D₁] at hfin
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (by norm_num : (4 : ℝ≥0∞) ≠ 0)] at hfin
    exact (lt_irrefl ⊤) hfin
  · intro hlt
    refine ⟨hmeas, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    rw [hnorm, lintegral_D_eq_four_mul_D₁]
    exact ENNReal.mul_lt_top (by norm_num : (4 : ℝ≥0∞) < ⊤) hlt

/-! ### Step 2: Level-Set Domain Sandwich `E(2) ⊆ D₁ ⊆ E(r_min)` -/

private def E (p q c : ℝ) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ c ≤ z.1 ^ p + z.2 ^ q}

private def E_open (p q c : ℝ) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ c < z.1 ^ p + z.2 ^ q}

private noncomputable def rMin (p q : ℝ) : ℝ :=
  min ((1 / 2 : ℝ) ^ p) ((1 / 2 : ℝ) ^ q)

private lemma rMin_pos (p q : ℝ) : 0 < rMin p q :=
  lt_min (rpow_pos_of_pos (by norm_num) p) (rpow_pos_of_pos (by norm_num) q)

private lemma E_two_subset_D₁ {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : E p q 2 ⊆ D₁ := by
  rintro ⟨x, y⟩ ⟨hx, hy, h2⟩
  refine ⟨hx, hy, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hx1 : x < 1 := by linarith
  have hy1 : y < 1 := by linarith
  have hxp : x ^ p < 1 := rpow_lt_one hx.le hx1 hp
  have hyq : y ^ q < 1 := rpow_lt_one hy.le hy1 hq
  linarith

private lemma D₁_subset_E_rMin {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : D₁ ⊆ E p q (rMin p q) := by
  rintro ⟨x, y⟩ ⟨hx, hy, h1⟩
  refine ⟨hx, hy, ?_⟩
  have hx0 : 0 ≤ x ^ p := rpow_nonneg hx.le p
  have hy0 : 0 ≤ y ^ q := rpow_nonneg hy.le q
  by_cases hxhalf : (1 / 2 : ℝ) ≤ x
  · have hpow : (1 / 2 : ℝ) ^ p ≤ x ^ p := rpow_le_rpow (by norm_num) hxhalf hp.le
    exact (min_le_left _ _).trans (le_add_of_le_of_nonneg hpow hy0)
  · have hyhalf : (1 / 2 : ℝ) ≤ y := by linarith
    have hpow : (1 / 2 : ℝ) ^ q ≤ y ^ q := rpow_le_rpow (by norm_num) hyhalf hq.le
    exact (min_le_right _ _).trans (le_add_of_nonneg_of_le hx0 hpow)

private lemma E_ae_eq_E_open {p q : ℝ} (hq : 0 < q) (c : ℝ) : E p q c =ᵐ[volume] E_open p q c := by
  let B : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1 ^ p + z.2 ^ q = c}
  have hB_meas : MeasurableSet B := by
    have h1 : MeasurableSet {z : ℝ × ℝ | 0 < z.1} :=
      (isOpen_lt continuous_const continuous_fst).measurableSet
    have h2 : MeasurableSet {z : ℝ × ℝ | 0 < z.2} :=
      (isOpen_lt continuous_const continuous_snd).measurableSet
    have h3 : MeasurableSet {z : ℝ × ℝ | z.1 ^ p + z.2 ^ q = c} :=
      measurableSet_eq_fun ((measurable_fst.pow_const p).add (measurable_snd.pow_const q))
        measurable_const
    simpa only [B, Set.ofPred_and] using h1.inter (h2.inter h3)
  have hB_vol : volume B = 0 := by
    change (volume.prod volume) B = 0
    rw [Measure.prod_apply hB_meas]
    have hfib : ∀ x : ℝ, volume (Prod.mk x ⁻¹' B) = 0 := by
      intro x
      have hsub : (Prod.mk x ⁻¹' B).Subsingleton := by
        intro y₁ hy₁ y₂ hy₂
        simp only [Set.mem_preimage, B, Set.mem_ofPred_eq] at hy₁ hy₂
        have heq : y₁ ^ q = y₂ ^ q := by linarith [hy₁.2.2, hy₂.2.2]
        exact rpow_left_injOn hq.ne' hy₁.2.1.le hy₂.2.1.le heq
      rcases hsub.eq_empty_or_singleton with hempty | ⟨y₀, hsing⟩
      · rw [hempty, measure_empty]
      · rw [hsing, Real.volume_singleton]
    simp_rw [hfib, lintegral_zero]
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · have hsub : E p q c \ E_open p q c ⊆ B := by
      rintro ⟨x, y⟩ ⟨⟨hx, hy, hle⟩, hnot⟩
      refine ⟨hx, hy, ?_⟩
      by_contra hne
      exact hnot ⟨hx, hy, lt_of_le_of_ne hle (Ne.symm hne)⟩
    exact measure_mono_null hsub hB_vol
  · have hsub : E_open p q c ⊆ E p q c := fun _ ⟨hx, hy, hlt⟩ => ⟨hx, hy, hlt.le⟩
    rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]

/-! ### Step 3: Generalized Polar Coordinates `T` and Integral Factorization -/

private noncomputable def T (p q : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (u.1 ^ (1 / p) * cos u.2 ^ (2 / p), u.1 ^ (1 / q) * sin u.2 ^ (2 / q))

private lemma T_pos {p q : ℝ} {u : ℝ × ℝ} (hr : 0 < u.1) (hθ : u.2 ∈ Set.Ioo 0 (π / 2)) :
    0 < (T p q u).1 ∧ 0 < (T p q u).2 := by
  have hcos : 0 < cos u.2 := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hsin : 0 < sin u.2 := sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩
  exact ⟨mul_pos (rpow_pos_of_pos hr _) (rpow_pos_of_pos hcos _),
    mul_pos (rpow_pos_of_pos hr _) (rpow_pos_of_pos hsin _)⟩

private lemma T_energy {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) {u : ℝ × ℝ}
    (hr : 0 < u.1) (hθ : u.2 ∈ Set.Ioo 0 (π / 2)) :
    (T p q u).1 ^ p + (T p q u).2 ^ q = u.1 := by
  have hcos : 0 < cos u.2 := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hsin : 0 < sin u.2 := sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩
  have h1 : (T p q u).1 ^ p = u.1 * cos u.2 ^ 2 := by
    dsimp only [T]
    rw [mul_rpow (rpow_nonneg hr.le _) (rpow_nonneg hcos.le _),
      ← rpow_mul hr.le, ← rpow_mul hcos.le, one_div_mul_cancel hp, rpow_one,
      div_mul_cancel₀ 2 hp, rpow_two]
  have h2 : (T p q u).2 ^ q = u.1 * sin u.2 ^ 2 := by
    dsimp only [T]
    rw [mul_rpow (rpow_nonneg hr.le _) (rpow_nonneg hsin.le _),
      ← rpow_mul hr.le, ← rpow_mul hsin.le, one_div_mul_cancel hq, rpow_one,
      div_mul_cancel₀ 2 hq, rpow_two]
  rw [h1, h2, ← mul_add, cos_sq_add_sin_sq, mul_one]

private lemma T_surj_point {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    ∃ θ ∈ Set.Ioo 0 (π / 2), T p q (x ^ p + y ^ q, θ) = (x, y) := by
  let r : ℝ := x ^ p + y ^ q
  have hxp : 0 < x ^ p := rpow_pos_of_pos hx p
  have hyq : 0 < y ^ q := rpow_pos_of_pos hy q
  have hr : 0 < r := add_pos hxp hyq
  have hdiv_pos : 0 < x ^ p / r := div_pos hxp hr
  have hdiv_lt1 : x ^ p / r < 1 := (div_lt_one hr).mpr (by dsimp only [r]; linarith)
  let t : ℝ := Real.sqrt (x ^ p / r)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hdiv_pos
  have ht_lt1 : t < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by simpa only [one_pow] using hdiv_lt1)
  let θ : ℝ := Real.arccos t
  have hθ_mem : θ ∈ Set.Ioo 0 (π / 2) :=
    ⟨Real.arccos_pos.mpr ht_lt1, Real.arccos_lt_pi_div_two.mpr ht_pos⟩
  refine ⟨θ, hθ_mem, ?_⟩
  have hcos : cos θ = t := Real.cos_arccos (by linarith) ht_lt1.le
  have hsin : sin θ = Real.sqrt (y ^ q / r) := by
    rw [Real.sin_arccos]
    congr 1
    dsimp only [t]
    rw [Real.sq_sqrt hdiv_pos.le]
    dsimp only [r]
    field_simp
    ring
  have hx_eq : r ^ (1 / p) * cos θ ^ (2 / p) = x := by
    rw [hcos]
    dsimp only [t]
    rw [Real.sqrt_eq_rpow, ← rpow_mul hdiv_pos.le]
    have hmul : (1 / 2 : ℝ) * (2 / p) = 1 / p := by ring
    rw [hmul, ← mul_rpow hr.le hdiv_pos.le, mul_div_cancel₀ _ hr.ne',
      ← rpow_mul hx.le, mul_one_div_cancel hp.ne', rpow_one]
  have hy_eq : r ^ (1 / q) * sin θ ^ (2 / q) = y := by
    have hdivy_pos : 0 < y ^ q / r := div_pos hyq hr
    rw [hsin, Real.sqrt_eq_rpow, ← rpow_mul hdivy_pos.le]
    have hmul : (1 / 2 : ℝ) * (2 / q) = 1 / q := by ring
    rw [hmul, ← mul_rpow hr.le hdivy_pos.le, mul_div_cancel₀ _ hr.ne',
      ← rpow_mul hy.le, mul_one_div_cancel hq.ne', rpow_one]
  exact Prod.ext hx_eq hy_eq

private lemma T_image_prod {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {S : Set ℝ}
    (hS_sub : S ⊆ Set.Ioi (0 : ℝ)) :
    T p q '' (S ×ˢ Set.Ioo 0 (π / 2)) =
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1 ^ p + z.2 ^ q ∈ S} := by
  ext ⟨x, y⟩
  simp only [Set.mem_image, Set.mem_prod, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨r, θ⟩, ⟨hrS, hθ⟩, hT⟩
    have hr : 0 < r := hS_sub hrS
    have hpos := T_pos (p := p) (q := q) hr hθ
    have hen := T_energy hp.ne' hq.ne' hr hθ
    rw [hT] at hpos hen
    exact ⟨hpos.1, hpos.2, by rwa [hen]⟩
  · rintro ⟨hx, hy, hmem⟩
    rcases T_surj_point hp hq hx hy with ⟨θ, hθ, hT⟩
    exact ⟨(x ^ p + y ^ q, θ), ⟨hmem, hθ⟩, hT⟩

private lemma T_image_Ioi {p q c : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : 0 ≤ c) :
    T p q '' (Set.Ioi c ×ˢ Set.Ioo 0 (π / 2)) = E_open p q c := by
  rw [T_image_prod hp hq (fun _ hr => lt_of_le_of_lt hc hr)]
  rfl

private lemma T_injOn {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Set.InjOn (T p q) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 (π / 2)) := by
  rintro ⟨r₁, θ₁⟩ h1 ⟨r₂, θ₂⟩ h2 hT
  have hr₁ : 0 < r₁ := h1.1
  have hr₂ : 0 < r₂ := h2.1
  have hθ₁ : θ₁ ∈ Set.Ioo 0 (π / 2) := h1.2
  have hθ₂ : θ₂ ∈ Set.Ioo 0 (π / 2) := h2.2
  have hr_eq : r₁ = r₂ := by
    have he1 := T_energy hp.ne' hq.ne' (u := (r₁, θ₁)) hr₁ hθ₁
    have he2 := T_energy hp.ne' hq.ne' (u := (r₂, θ₂)) hr₂ hθ₂
    rw [hT] at he1
    exact he1.symm.trans he2
  subst hr_eq
  have hfst : r₁ ^ (1 / p) * cos θ₁ ^ (2 / p) = r₁ ^ (1 / p) * cos θ₂ ^ (2 / p) :=
    congrArg Prod.fst hT
  have hpow_cos : cos θ₁ ^ (2 / p) = cos θ₂ ^ (2 / p) :=
    mul_left_cancel₀ (rpow_pos_of_pos hr₁ _).ne' hfst
  have hcos₁ : 0 < cos θ₁ := cos_pos_of_mem_Ioo ⟨by linarith [hθ₁.1, pi_pos], hθ₁.2⟩
  have hcos₂ : 0 < cos θ₂ := cos_pos_of_mem_Ioo ⟨by linarith [hθ₂.1, pi_pos], hθ₂.2⟩
  have hcos_eq : cos θ₁ = cos θ₂ :=
    rpow_left_injOn (div_pos two_pos hp).ne' hcos₁.le hcos₂.le hpow_cos
  have hIcc₁ : θ₁ ∈ Set.Icc 0 π := ⟨hθ₁.1.le, by linarith [hθ₁.2, pi_pos]⟩
  have hIcc₂ : θ₂ ∈ Set.Icc 0 π := ⟨hθ₂.1.le, by linarith [hθ₂.2, pi_pos]⟩
  exact Prod.ext rfl (injOn_cos hIcc₁ hIcc₂ hcos_eq)

private noncomputable def fderivT (p q : ℝ) (u : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![(1 / p) * u.1 ^ (1 / p - 1) * cos u.2 ^ (2 / p),
       -(2 / p) * u.1 ^ (1 / p) * cos u.2 ^ (2 / p - 1) * sin u.2;
       (1 / q) * u.1 ^ (1 / q - 1) * sin u.2 ^ (2 / q),
       (2 / q) * u.1 ^ (1 / q) * sin u.2 ^ (2 / q - 1) * cos u.2]).toContinuousLinearMap

private lemma hasFDerivAt_T {p q : ℝ} {u : ℝ × ℝ}
    (hr : 0 < u.1) (hθ : u.2 ∈ Set.Ioo 0 (π / 2)) :
    HasFDerivAt (T p q) (fderivT p q u) u := by
  have hcos : 0 < cos u.2 := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hsin : 0 < sin u.2 := sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩
  have hr1 : HasFDerivAt (fun z : ℝ × ℝ => z.1 ^ (1 / p))
      (((1 / p) * u.1 ^ (1 / p - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
    (hasDerivAt_rpow_const (Or.inl hr.ne')).comp_hasFDerivAt u hasFDerivAt_fst
  have hc1 : HasFDerivAt (fun z : ℝ × ℝ => cos z.2 ^ (2 / p))
      (((2 / p) * cos u.2 ^ (2 / p - 1) * (-sin u.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) u :=
    ((hasDerivAt_rpow_const (Or.inl hcos.ne')).comp u.2 (hasDerivAt_cos u.2)).comp_hasFDerivAt
      u hasFDerivAt_snd
  have hr2 : HasFDerivAt (fun z : ℝ × ℝ => z.1 ^ (1 / q))
      (((1 / q) * u.1 ^ (1 / q - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
    (hasDerivAt_rpow_const (Or.inl hr.ne')).comp_hasFDerivAt u hasFDerivAt_fst
  have hs2 : HasFDerivAt (fun z : ℝ × ℝ => sin z.2 ^ (2 / q))
      (((2 / q) * sin u.2 ^ (2 / q - 1) * cos u.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) u :=
    ((hasDerivAt_rpow_const (Or.inl hsin.ne')).comp u.2 (hasDerivAt_sin u.2)).comp_hasFDerivAt
      u hasFDerivAt_snd
  have hprod := (hr1.mul hc1).prodMk (hr2.mul hs2)
  have heq :
      (((u.1 ^ (1 / p)) • (((2 / p) * cos u.2 ^ (2 / p - 1) * (-sin u.2)) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) +
          (cos u.2 ^ (2 / p)) • (((1 / p) * u.1 ^ (1 / p - 1)) •
            ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        ((u.1 ^ (1 / q)) • (((2 / q) * sin u.2 ^ (2 / q - 1) * cos u.2) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) +
          (sin u.2 ^ (2 / q)) • (((1 / q) * u.1 ^ (1 / q - 1)) •
            ContinuousLinearMap.fst ℝ ℝ ℝ))) = fderivT p q u := by
    unfold fderivT
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
    · simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    · simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
  rw [heq] at hprod
  exact hprod

private lemma det_fderivT {p q : ℝ} {u : ℝ × ℝ}
    (hr : 0 < u.1) (hθ : u.2 ∈ Set.Ioo 0 (π / 2)) :
    (fderivT p q u).det =
      (2 / (p * q)) * u.1 ^ (1 / p + 1 / q - 1) * cos u.2 ^ (2 / p - 1) *
        sin u.2 ^ (2 / q - 1) := by
  have hcos : 0 < cos u.2 := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hsin : 0 < sin u.2 := sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩
  unfold fderivT
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  have hr_exp1 : u.1 ^ (1 / p - 1) * u.1 ^ (1 / q) = u.1 ^ (1 / p + 1 / q - 1) := by
    rw [← rpow_add hr]; congr 1; ring
  have hr_exp2 : u.1 ^ (1 / p) * u.1 ^ (1 / q - 1) = u.1 ^ (1 / p + 1 / q - 1) := by
    rw [← rpow_add hr]; congr 1; ring
  have hc_exp : cos u.2 ^ (2 / p) * cos u.2 = cos u.2 ^ (2 / p - 1) * cos u.2 ^ 2 := by
    rw [show cos u.2 ^ (2 / p) * cos u.2 = cos u.2 ^ (2 / p) * cos u.2 ^ (1 : ℝ) by rw [rpow_one]]
    rw [← rpow_add hcos, ← rpow_two (cos u.2), ← rpow_add hcos]
    congr 1; ring
  have hs_exp : sin u.2 * sin u.2 ^ (2 / q) = sin u.2 ^ (2 / q - 1) * sin u.2 ^ 2 := by
    rw [show sin u.2 * sin u.2 ^ (2 / q) = sin u.2 ^ (1 : ℝ) * sin u.2 ^ (2 / q) by rw [rpow_one]]
    rw [← rpow_add hsin, ← rpow_two (sin u.2), ← rpow_add hsin]
    congr 1; ring
  let A : ℝ :=
    (2 / (p * q)) * u.1 ^ (1 / p + 1 / q - 1) * cos u.2 ^ (2 / p - 1) * sin u.2 ^ (2 / q - 1)
  have h1 :
      ((1 / p) * u.1 ^ (1 / p - 1) * cos u.2 ^ (2 / p)) *
          ((2 / q) * u.1 ^ (1 / q) * sin u.2 ^ (2 / q - 1) * cos u.2) = A * cos u.2 ^ 2 := by
    calc
      ((1 / p) * u.1 ^ (1 / p - 1) * cos u.2 ^ (2 / p)) *
          ((2 / q) * u.1 ^ (1 / q) * sin u.2 ^ (2 / q - 1) * cos u.2)
          = (2 / (p * q)) * (u.1 ^ (1 / p - 1) * u.1 ^ (1 / q)) *
              (cos u.2 ^ (2 / p) * cos u.2) * sin u.2 ^ (2 / q - 1) := by ring
      _ = A * cos u.2 ^ 2 := by
            rw [hr_exp1, hc_exp]
            dsimp only [A]
            ring
  have h2 :
      -(-(2 / p) * u.1 ^ (1 / p) * cos u.2 ^ (2 / p - 1) * sin u.2 *
          ((1 / q) * u.1 ^ (1 / q - 1) * sin u.2 ^ (2 / q))) = A * sin u.2 ^ 2 := by
    calc
      -(-(2 / p) * u.1 ^ (1 / p) * cos u.2 ^ (2 / p - 1) * sin u.2 *
          ((1 / q) * u.1 ^ (1 / q - 1) * sin u.2 ^ (2 / q)))
          = (2 / (p * q)) * (u.1 ^ (1 / p) * u.1 ^ (1 / q - 1)) * cos u.2 ^ (2 / p - 1) *
              (sin u.2 * sin u.2 ^ (2 / q)) := by ring
      _ = A * sin u.2 ^ 2 := by
            rw [hr_exp2, hs_exp]
            dsimp only [A]
            ring
  rw [sub_eq_add_neg, h1, h2]
  calc
    A * cos u.2 ^ 2 + A * sin u.2 ^ 2 = A * (cos u.2 ^ 2 + sin u.2 ^ 2) := by ring
    _ = A := by rw [cos_sq_add_sin_sq, mul_one]

private noncomputable def angularIntegrand (u v θ : ℝ) : ℝ :=
  cos θ ^ u * sin θ ^ v

private noncomputable def angularLIntegral (u v : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Set.Ioo 0 (π / 2), ENNReal.ofReal (angularIntegrand u v θ)

private lemma lintegral_T_image_prod {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {S : Set ℝ}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Set.Ioi (0 : ℝ)) :
    (∫⁻ z in T p q '' (S ×ˢ Set.Ioo 0 (π / 2)), ENNReal.ofReal (integrand p q z)) =
      ENNReal.ofReal (2 / (p * q)) * angularLIntegral (2 / p - 1) (2 / q - 1) *
        ∫⁻ r in S, ENNReal.ofReal (r ^ (1 / p + 1 / q - 2)) := by
  let U : Set (ℝ × ℝ) := S ×ˢ Set.Ioo 0 (π / 2)
  have hU_meas : MeasurableSet U := hS_meas.prod measurableSet_Ioo
  have hderiv : ∀ u ∈ U, HasFDerivWithinAt (T p q) (fderivT p q u) U u :=
    fun u hu => (hasFDerivAt_T (hS_sub hu.1) hu.2).hasFDerivWithinAt
  have hinj : Set.InjOn (T p q) U :=
    (T_injOn hp hq).mono (Set.prod_mono hS_sub Subset.rfl)
  change (∫⁻ z in T p q '' U, ENNReal.ofReal (integrand p q z)) = _
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU_meas hderiv hinj]
  have hcongr :
      (∫⁻ u in U, ENNReal.ofReal |(fderivT p q u).det| * ENNReal.ofReal (integrand p q (T p q u))) =
        ∫⁻ u in U,
          (ENNReal.ofReal (2 / (p * q)) * ENNReal.ofReal (u.1 ^ (1 / p + 1 / q - 2))) *
            ENNReal.ofReal (angularIntegrand (2 / p - 1) (2 / q - 1) u.2) := by
    refine setLIntegral_congr_fun hU_meas (fun u hu => ?_)
    have hr : 0 < u.1 := hS_sub hu.1
    have hθ : u.2 ∈ Set.Ioo 0 (π / 2) := hu.2
    have hcos : 0 < cos u.2 := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    have hsin : 0 < sin u.2 := sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩
    have hposT := T_pos (p := p) (q := q) hr hθ
    have hen := T_energy hp.ne' hq.ne' hr hθ
    have hint_eq : integrand p q (T p q u) = u.1⁻¹ := by
      dsimp only [integrand]
      rw [abs_of_pos hposT.1, abs_of_pos hposT.2, hen, one_div]
    have hdet_pos : 0 ≤ (fderivT p q u).det := by
      rw [det_fderivT hr hθ]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (rpow_nonneg hr.le _))
        (rpow_nonneg hcos.le _)) (rpow_nonneg hsin.le _)
    have hdet_abs : |(fderivT p q u).det| = (fderivT p q u).det := abs_of_nonneg hdet_pos
    have hrad_exp : u.1 ^ (1 / p + 1 / q - 1) * u.1⁻¹ = u.1 ^ (1 / p + 1 / q - 2) := by
      rw [← rpow_neg_one u.1, ← rpow_add hr]
      congr 1; ring
    have hrad_nn : 0 ≤ u.1 ^ (1 / p + 1 / q - 2) := rpow_nonneg hr.le _
    have hcoef_nn : 0 ≤ (2 / (p * q)) := by positivity
    rw [← ENNReal.ofReal_mul (abs_nonneg _), hdet_abs, det_fderivT hr hθ, hint_eq]
    have hreal :
        ((2 / (p * q)) * u.1 ^ (1 / p + 1 / q - 1) * cos u.2 ^ (2 / p - 1) *
            sin u.2 ^ (2 / q - 1)) * u.1⁻¹ =
          ((2 / (p * q)) * u.1 ^ (1 / p + 1 / q - 2)) *
            angularIntegrand (2 / p - 1) (2 / q - 1) u.2 := by
      dsimp only [angularIntegrand]
      calc
        ((2 / (p * q)) * u.1 ^ (1 / p + 1 / q - 1) * cos u.2 ^ (2 / p - 1) *
            sin u.2 ^ (2 / q - 1)) * u.1⁻¹
            = (2 / (p * q)) * (u.1 ^ (1 / p + 1 / q - 1) * u.1⁻¹) *
                (cos u.2 ^ (2 / p - 1) * sin u.2 ^ (2 / q - 1)) := by ring
        _ = ((2 / (p * q)) * u.1 ^ (1 / p + 1 / q - 2)) *
              (cos u.2 ^ (2 / p - 1) * sin u.2 ^ (2 / q - 1)) := by rw [hrad_exp]
    rw [hreal, ENNReal.ofReal_mul (mul_nonneg hcoef_nn hrad_nn), ENNReal.ofReal_mul hcoef_nn]
  rw [hcongr]
  have haemeas :
      AEMeasurable
        (fun u : ℝ × ℝ =>
          (ENNReal.ofReal (2 / (p * q)) * ENNReal.ofReal (u.1 ^ (1 / p + 1 / q - 2))) *
            ENNReal.ofReal (angularIntegrand (2 / p - 1) (2 / q - 1) u.2))
        ((volume.prod volume).restrict U) := by
    refine Measurable.aemeasurable ?_
    refine ((measurable_const.mul (ENNReal.measurable_ofReal.comp
      (measurable_fst.pow_const _))).mul (ENNReal.measurable_ofReal.comp ?_))
    exact ((continuous_cos.comp continuous_snd).measurable.pow_const _).mul
      ((continuous_sin.comp continuous_snd).measurable.pow_const _)
  change (∫⁻ u in S ×ˢ Set.Ioo 0 (π / 2), _) = _
  rw [Measure.volume_eq_prod, setLIntegral_prod _ haemeas]
  have hinner :
      (fun r : ℝ =>
        ∫⁻ θ in Set.Ioo 0 (π / 2),
          (ENNReal.ofReal (2 / (p * q)) * ENNReal.ofReal (r ^ (1 / p + 1 / q - 2))) *
            ENNReal.ofReal (angularIntegrand (2 / p - 1) (2 / q - 1) θ)) =
      fun r : ℝ =>
        (ENNReal.ofReal (2 / (p * q)) * angularLIntegral (2 / p - 1) (2 / q - 1)) *
          ENNReal.ofReal (r ^ (1 / p + 1 / q - 2)) := by
    ext r
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    dsimp only [angularLIntegral]
    ring
  rw [hinner]
  exact lintegral_const_mul
    (ENNReal.ofReal (2 / (p * q)) * angularLIntegral (2 / p - 1) (2 / q - 1))
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))

private lemma lintegral_E_eq_factor {p q c : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) :
    (∫⁻ z in E p q c, ENNReal.ofReal (integrand p q z)) =
      ENNReal.ofReal (2 / (p * q)) * angularLIntegral (2 / p - 1) (2 / q - 1) *
        ∫⁻ r in Set.Ioi c, ENNReal.ofReal (r ^ (1 / p + 1 / q - 2)) := by
  rw [setLIntegral_congr (E_ae_eq_E_open hq c), ← T_image_Ioi hp hq hc.le]
  exact lintegral_T_image_prod hp hq measurableSet_Ioi (fun _ hr => hc.trans hr)

/-! ### Step 4: Angular Factor `0 < F(u, v) < ∞` for `u, v > -1` -/

private lemma angularIntegrand_nonneg {u v θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) :
    0 ≤ angularIntegrand u v θ := by
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hsin : 0 < sin θ := sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩
  exact mul_nonneg (rpow_nonneg hcos.le u) (rpow_nonneg hsin.le v)

private lemma angularLIntegral_pos (u v : ℝ) : 0 < angularLIntegral u v := by
  let J : Set ℝ := Set.Icc (π / 6) (π / 3)
  have hJ_sub : J ⊆ Set.Ioo 0 (π / 2) := fun θ hθ =>
    ⟨lt_of_lt_of_le (by positivity) hθ.1, lt_of_le_of_lt hθ.2 (by linarith [pi_pos])⟩
  let c₀ : ℝ := min ((1 / 2 : ℝ) ^ u) 1 * min ((1 / 2 : ℝ) ^ v) 1
  have hc₀_pos : 0 < c₀ :=
    mul_pos (lt_min (rpow_pos_of_pos (by norm_num) u) zero_lt_one)
      (lt_min (rpow_pos_of_pos (by norm_num) v) zero_lt_one)
  have hle : ∀ θ ∈ J, ENNReal.ofReal c₀ ≤ ENNReal.ofReal (angularIntegrand u v θ) := by
    intro θ hθ
    refine ENNReal.ofReal_le_ofReal ?_
    have hθ0 : 0 ≤ θ := (hJ_sub hθ).1.le
    have hcos_lo : (1 / 2 : ℝ) ≤ cos θ := by
      rw [← cos_pi_div_three]
      exact cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [(hJ_sub hθ).2, pi_pos]) hθ.2
    have hcos_hi : cos θ ≤ 1 := cos_le_one θ
    have hsin_lo : (1 / 2 : ℝ) ≤ sin θ := by
      rw [← sin_pi_div_six]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ0, pi_pos])
        (hθ.2.trans (by linarith [pi_pos])) hθ.1
    have hsin_hi : sin θ ≤ 1 := sin_le_one θ
    have hcos_pow : min ((1 / 2 : ℝ) ^ u) 1 ≤ cos θ ^ u := by
      rcases le_or_gt 0 u with hu | hu
      · exact (min_le_left _ _).trans (rpow_le_rpow (by norm_num) hcos_lo hu)
      · have h1 : (1 : ℝ) ^ u ≤ cos θ ^ u :=
          rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hcos_lo) hcos_hi hu.le
        rw [one_rpow] at h1
        exact (min_le_right _ _).trans h1
    have hsin_pow : min ((1 / 2 : ℝ) ^ v) 1 ≤ sin θ ^ v := by
      rcases le_or_gt 0 v with hv | hv
      · exact (min_le_left _ _).trans (rpow_le_rpow (by norm_num) hsin_lo hv)
      · have h1 : (1 : ℝ) ^ v ≤ sin θ ^ v :=
          rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hsin_lo) hsin_hi hv.le
        rw [one_rpow] at h1
        exact (min_le_right _ _).trans h1
    exact mul_le_mul hcos_pow hsin_pow
      (lt_min (rpow_pos_of_pos (by norm_num) v) zero_lt_one).le
      (rpow_nonneg (lt_of_lt_of_le (by norm_num) hcos_lo).le u)
  have h1 : ENNReal.ofReal c₀ * volume J ≤ ∫⁻ θ in J, ENNReal.ofReal (angularIntegrand u v θ) := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ hle)
  have hvol : ENNReal.ofReal (π / 6) = volume J := by
    dsimp only [J]
    rw [Real.volume_Icc]
    congr 1; ring
  have hpos_const : 0 < ENNReal.ofReal c₀ * volume J := by
    rw [← hvol]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀_pos).ne'
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  exact hpos_const.trans_le (h1.trans (lintegral_mono_set hJ_sub))

private lemma continuousOn_angularIntegrand (u v : ℝ) :
    ContinuousOn (angularIntegrand u v) (Set.Ioo 0 (π / 2)) := by
  intro θ hθ
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hsin : 0 < sin θ := sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩
  exact ((continuous_cos.continuousAt.rpow_const (Or.inl hcos.ne')).mul
    (continuous_sin.continuousAt.rpow_const (Or.inl hsin.ne'))).continuousWithinAt

private lemma angularIntegrand_intervalIntegrable {u v s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : s + t < π / 2) :
    IntervalIntegrable (angularIntegrand u v) volume s (π / 2 - t) := by
  have hsub : Set.uIcc s (π / 2 - t) ⊆ Set.Ioo 0 (π / 2) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact fun θ hθ => ⟨lt_of_lt_of_le hs hθ.1, lt_of_le_of_lt hθ.2 (by linarith)⟩
  exact ((continuousOn_angularIntegrand u v).mono hsub).intervalIntegrable

private lemma angular_ibp_step1 {u v s t : ℝ} (hv : -1 < v) (hs : 0 < s) (ht : 0 < t)
    (hst : s + t < π / 2) :
    ∫ θ in s..(π / 2 - t), angularIntegrand u v θ =
      (cos (π / 2 - t) ^ (u + 1) * sin (π / 2 - t) ^ (v + 1) -
          cos s ^ (u + 1) * sin s ^ (v + 1)) / (v + 1) +
        ((u + v + 2) / (v + 1)) * ∫ θ in s..(π / 2 - t), angularIntegrand u (v + 2) θ := by
  let b : ℝ := π / 2 - t
  let g : ℝ → ℝ := fun θ => cos θ ^ (u + 1) * sin θ ^ (v + 1) / (v + 1)
  let g' : ℝ → ℝ := fun θ =>
    angularIntegrand u v θ - ((u + v + 2) / (v + 1)) * angularIntegrand u (v + 2) θ
  have hv1 : v + 1 ≠ 0 := by linarith
  have hderiv : ∀ θ ∈ Set.uIcc s b, HasDerivAt g (g' θ) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le (by dsimp only [b]; linarith)] at hθ
    have hθ_mem : θ ∈ Set.Ioo 0 (π / 2) :=
      ⟨lt_of_lt_of_le hs hθ.1, lt_of_le_of_lt hθ.2 (by dsimp only [b]; linarith)⟩
    have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ_mem.1, pi_pos], hθ_mem.2⟩
    have hsin : 0 < sin θ := sin_pos_of_mem_Ioo ⟨hθ_mem.1, by linarith [hθ_mem.2, pi_pos]⟩
    have hc : HasDerivAt (fun x => cos x ^ (u + 1)) ((u + 1) * cos θ ^ u * (-sin θ)) θ := by
      simpa only [Function.comp_def, add_sub_cancel_right] using
        (hasDerivAt_rpow_const (p := u + 1) (Or.inl hcos.ne')).comp θ (hasDerivAt_cos θ)
    have hsn : HasDerivAt (fun x => sin x ^ (v + 1)) ((v + 1) * sin θ ^ v * cos θ) θ := by
      simpa only [Function.comp_def, add_sub_cancel_right] using
        (hasDerivAt_rpow_const (p := v + 1) (Or.inl hsin.ne')).comp θ (hasDerivAt_sin θ)
    have hmul := (hc.mul hsn).div_const (v + 1)
    have hsin_add : sin θ * sin θ ^ (v + 1) = sin θ ^ (v + 2) := by
      rw [show sin θ * sin θ ^ (v + 1) = sin θ ^ (1 : ℝ) * sin θ ^ (v + 1) by rw [rpow_one],
        ← rpow_add hsin]
      congr 1; ring
    have hcos_add : cos θ ^ (u + 1) * cos θ = cos θ ^ (u + 2) := by
      rw [show cos θ ^ (u + 1) * cos θ = cos θ ^ (u + 1) * cos θ ^ (1 : ℝ) by rw [rpow_one],
        ← rpow_add hcos]
      congr 1; ring
    have hcos_sq : cos θ ^ (u + 2) = cos θ ^ u * (1 - sin θ ^ 2) := by
      rw [rpow_add hcos, rpow_two,
        show cos θ ^ 2 = 1 - sin θ ^ 2 by linarith [cos_sq_add_sin_sq θ]]
    have hsin_sq : sin θ ^ v * sin θ ^ 2 = sin θ ^ (v + 2) := by
      rw [← rpow_two (sin θ), ← rpow_add hsin]
    have hval :
        ((u + 1) * cos θ ^ u * (-sin θ) * sin θ ^ (v + 1) +
            cos θ ^ (u + 1) * ((v + 1) * sin θ ^ v * cos θ)) / (v + 1) = g' θ := by
      dsimp only [g', angularIntegrand]
      have h1 : cos θ ^ u * sin θ * sin θ ^ (v + 1) = cos θ ^ u * sin θ ^ (v + 2) := by
        rw [mul_assoc, hsin_add]
      have h2 : cos θ ^ (u + 1) * sin θ ^ v * cos θ =
          cos θ ^ u * sin θ ^ v - cos θ ^ u * sin θ ^ (v + 2) := by
        calc
          cos θ ^ (u + 1) * sin θ ^ v * cos θ = (cos θ ^ (u + 1) * cos θ) * sin θ ^ v := by ring
          _ = cos θ ^ u * (1 - sin θ ^ 2) * sin θ ^ v := by rw [hcos_add, hcos_sq]
          _ = cos θ ^ u * sin θ ^ v - cos θ ^ u * (sin θ ^ v * sin θ ^ 2) := by ring
          _ = cos θ ^ u * sin θ ^ v - cos θ ^ u * sin θ ^ (v + 2) := by rw [hsin_sq]
      calc
        ((u + 1) * cos θ ^ u * (-sin θ) * sin θ ^ (v + 1) +
              cos θ ^ (u + 1) * ((v + 1) * sin θ ^ v * cos θ)) / (v + 1)
            = (-(u + 1) * (cos θ ^ u * sin θ * sin θ ^ (v + 1)) +
                (v + 1) * (cos θ ^ (u + 1) * sin θ ^ v * cos θ)) / (v + 1) := by ring
        _ = (-(u + 1) * (cos θ ^ u * sin θ ^ (v + 2)) +
                (v + 1) * (cos θ ^ u * sin θ ^ v - cos θ ^ u * sin θ ^ (v + 2))) / (v + 1) := by
              rw [h1, h2]
        _ = cos θ ^ u * sin θ ^ v - (u + v + 2) / (v + 1) * (cos θ ^ u * sin θ ^ (v + 2)) := by
              field_simp
              ring
    rwa [hval] at hmul
  have hint1 := angularIntegrand_intervalIntegrable (u := u) (v := v) hs ht hst
  have hint2 := angularIntegrand_intervalIntegrable (u := u) (v := v + 2) hs ht hst
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hint1.sub (hint2.const_mul _))
  rw [intervalIntegral.integral_sub hint1 (hint2.const_mul _),
    intervalIntegral.integral_const_mul] at hftc
  have hsub : g b - g s =
      (cos b ^ (u + 1) * sin b ^ (v + 1) - cos s ^ (u + 1) * sin s ^ (v + 1)) / (v + 1) := by
    dsimp only [g]
    ring
  linarith

private lemma angular_ibp_step2 {u v s t : ℝ} (hu : -1 < u) (hs : 0 < s) (ht : 0 < t)
    (hst : s + t < π / 2) :
    ∫ θ in s..(π / 2 - t), angularIntegrand u (v + 2) θ =
      (-cos (π / 2 - t) ^ (u + 1) * sin (π / 2 - t) ^ (v + 3) +
          cos s ^ (u + 1) * sin s ^ (v + 3)) / (u + 1) +
        ((u + v + 4) / (u + 1)) * ∫ θ in s..(π / 2 - t), angularIntegrand (u + 2) (v + 2) θ := by
  let b : ℝ := π / 2 - t
  let h : ℝ → ℝ := fun θ => -(cos θ ^ (u + 1) * sin θ ^ (v + 3) / (u + 1))
  let h' : ℝ → ℝ := fun θ =>
    angularIntegrand u (v + 2) θ -
      ((u + v + 4) / (u + 1)) * angularIntegrand (u + 2) (v + 2) θ
  have hu1 : u + 1 ≠ 0 := by linarith
  have hderiv : ∀ θ ∈ Set.uIcc s b, HasDerivAt h (h' θ) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le (by dsimp only [b]; linarith)] at hθ
    have hθ_mem : θ ∈ Set.Ioo 0 (π / 2) :=
      ⟨lt_of_lt_of_le hs hθ.1, lt_of_le_of_lt hθ.2 (by dsimp only [b]; linarith)⟩
    have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ_mem.1, pi_pos], hθ_mem.2⟩
    have hsin : 0 < sin θ := sin_pos_of_mem_Ioo ⟨hθ_mem.1, by linarith [hθ_mem.2, pi_pos]⟩
    have hc : HasDerivAt (fun x => cos x ^ (u + 1)) ((u + 1) * cos θ ^ u * (-sin θ)) θ := by
      simpa only [Function.comp_def, add_sub_cancel_right] using
        (hasDerivAt_rpow_const (p := u + 1) (Or.inl hcos.ne')).comp θ (hasDerivAt_cos θ)
    have hsn : HasDerivAt (fun x => sin x ^ (v + 3)) ((v + 3) * sin θ ^ (v + 2) * cos θ) θ := by
      have hexp : v + 3 - 1 = v + 2 := by ring
      simpa only [Function.comp_def, hexp] using
        (hasDerivAt_rpow_const (p := v + 3) (Or.inl hsin.ne')).comp θ (hasDerivAt_sin θ)
    have hneg := ((hc.mul hsn).div_const (u + 1)).neg
    have hcos_add : cos θ ^ (u + 1) * cos θ = cos θ ^ (u + 2) := by
      rw [show cos θ ^ (u + 1) * cos θ = cos θ ^ (u + 1) * cos θ ^ (1 : ℝ) by rw [rpow_one],
        ← rpow_add hcos]
      congr 1; ring
    have hsin_add : sin θ * sin θ ^ (v + 3) = sin θ ^ (v + 4) := by
      rw [show sin θ * sin θ ^ (v + 3) = sin θ ^ (1 : ℝ) * sin θ ^ (v + 3) by rw [rpow_one],
        ← rpow_add hsin]
      congr 1; ring
    have hsin_sq : sin θ ^ (v + 4) = sin θ ^ (v + 2) * (1 - cos θ ^ 2) := by
      rw [show v + 4 = (v + 2) + 2 by ring, rpow_add hsin, rpow_two,
        show sin θ ^ 2 = 1 - cos θ ^ 2 by linarith [cos_sq_add_sin_sq θ]]
    have hcos_sq : cos θ ^ u * cos θ ^ 2 = cos θ ^ (u + 2) := by
      rw [← rpow_two (cos θ), ← rpow_add hcos]
    have hval :
        -(((u + 1) * cos θ ^ u * (-sin θ) * sin θ ^ (v + 3) +
            cos θ ^ (u + 1) * ((v + 3) * sin θ ^ (v + 2) * cos θ)) / (u + 1)) = h' θ := by
      dsimp only [h', angularIntegrand]
      have h1 : cos θ ^ u * sin θ * sin θ ^ (v + 3) =
          cos θ ^ u * sin θ ^ (v + 2) - cos θ ^ (u + 2) * sin θ ^ (v + 2) := by
        calc
          cos θ ^ u * sin θ * sin θ ^ (v + 3) = cos θ ^ u * (sin θ * sin θ ^ (v + 3)) := by ring
          _ = cos θ ^ u * (sin θ ^ (v + 2) * (1 - cos θ ^ 2)) := by rw [hsin_add, hsin_sq]
          _ = cos θ ^ u * sin θ ^ (v + 2) - (cos θ ^ u * cos θ ^ 2) * sin θ ^ (v + 2) := by ring
          _ = cos θ ^ u * sin θ ^ (v + 2) - cos θ ^ (u + 2) * sin θ ^ (v + 2) := by rw [hcos_sq]
      have h2 : cos θ ^ (u + 1) * sin θ ^ (v + 2) * cos θ = cos θ ^ (u + 2) * sin θ ^ (v + 2) := by
        calc
          cos θ ^ (u + 1) * sin θ ^ (v + 2) * cos θ =
              (cos θ ^ (u + 1) * cos θ) * sin θ ^ (v + 2) := by ring
          _ = cos θ ^ (u + 2) * sin θ ^ (v + 2) := by rw [hcos_add]
      calc
        -(((u + 1) * cos θ ^ u * (-sin θ) * sin θ ^ (v + 3) +
              cos θ ^ (u + 1) * ((v + 3) * sin θ ^ (v + 2) * cos θ)) / (u + 1))
            = ((u + 1) * (cos θ ^ u * sin θ * sin θ ^ (v + 3)) -
                (v + 3) * (cos θ ^ (u + 1) * sin θ ^ (v + 2) * cos θ)) / (u + 1) := by ring
        _ = ((u + 1) * (cos θ ^ u * sin θ ^ (v + 2) - cos θ ^ (u + 2) * sin θ ^ (v + 2)) -
                (v + 3) * (cos θ ^ (u + 2) * sin θ ^ (v + 2))) / (u + 1) := by rw [h1, h2]
        _ = cos θ ^ u * sin θ ^ (v + 2) -
              (u + v + 4) / (u + 1) * (cos θ ^ (u + 2) * sin θ ^ (v + 2)) := by
              field_simp
              ring
    rwa [hval] at hneg
  have hint1 := angularIntegrand_intervalIntegrable (u := u) (v := v + 2) hs ht hst
  have hint2 := angularIntegrand_intervalIntegrable (u := u + 2) (v := v + 2) hs ht hst
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hint1.sub (hint2.const_mul _))
  rw [intervalIntegral.integral_sub hint1 (hint2.const_mul _),
    intervalIntegral.integral_const_mul] at hftc
  have hsub : h b - h s =
      (-cos b ^ (u + 1) * sin b ^ (v + 3) + cos s ^ (u + 1) * sin s ^ (v + 3)) / (u + 1) := by
    dsimp only [h]
    ring
  linarith

private lemma angularIntegrand_shifted_integrableOn {u v : ℝ} (hu : -1 < u) (hv : -1 < v) :
    IntegrableOn (angularIntegrand (u + 2) (v + 2)) (Set.Ioo 0 (π / 2)) := by
  have hcont : Continuous (angularIntegrand (u + 2) (v + 2)) :=
    (continuous_cos.rpow_const fun _ => Or.inr (by linarith)).mul
      (continuous_sin.rpow_const fun _ => Or.inr (by linarith))
  exact (hcont.continuousOn.integrableOn_Icc (a := 0) (b := π / 2)).mono_set Set.Ioo_subset_Icc_self

private lemma angularLIntegral_lt_top {u v : ℝ} (hu : -1 < u) (hv : -1 < v) :
    angularLIntegral u v < ⊤ := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 4)
  let I : ℕ → Set ℝ := fun n => Set.Icc (ε n) (π / 2 - ε n)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by dsimp only [ε]; positivity
  have hε_sum : ∀ n : ℕ, ε n + ε n < π / 2 := fun n => by
    have h4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : ε n ≤ 1 / 4 := by
      dsimp only [ε]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) h4
    linarith [pi_gt_three]
  have hI_sub : ∀ n : ℕ, I n ⊆ Set.Ioo 0 (π / 2) := fun n θ hθ =>
    ⟨lt_of_lt_of_le (hε_pos n) hθ.1, lt_of_le_of_lt hθ.2 (by linarith [hε_pos n])⟩
  have hI_mono : Monotone I := by
    intro m n hmn θ hθ
    have hle : ε n ≤ ε m := by
      dsimp only [ε]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by linarith [Nat.cast_le (α := ℝ).mpr hmn])
    exact ⟨hle.trans hθ.1, hθ.2.trans (by linarith)⟩
  have hI_union : ⋃ n, I n = Set.Ioo 0 (π / 2) := by
    ext θ
    simp only [Set.mem_iUnion, Set.mem_Ioo, I]
    constructor
    · rintro ⟨n, hθ⟩
      exact hI_sub n hθ
    · rintro ⟨h0, hπ⟩
      rcases exists_nat_one_div_lt (lt_min h0 (by linarith : 0 < π / 2 - θ)) with ⟨n, hn⟩
      have hε_lt : ε n < min θ (π / 2 - θ) := by
        have hle : ε n ≤ 1 / ((n : ℝ) + 1) := by
          dsimp only [ε]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        exact hle.trans_lt hn
      exact ⟨n, (lt_of_lt_of_le hε_lt (min_le_left _ _)).le,
        by linarith [lt_of_lt_of_le hε_lt (min_le_right _ _)]⟩
  let g_val : ℕ → ℝ := fun n =>
    (cos (π / 2 - ε n) ^ (u + 1) * sin (π / 2 - ε n) ^ (v + 1) -
        cos (ε n) ^ (u + 1) * sin (ε n) ^ (v + 1)) / (v + 1) +
      ((u + v + 2) / (v + 1)) *
        ((-cos (π / 2 - ε n) ^ (u + 1) * sin (π / 2 - ε n) ^ (v + 3) +
            cos (ε n) ^ (u + 1) * sin (ε n) ^ (v + 3)) / (u + 1))
  let C : ℝ := ((u + v + 2) / (v + 1)) * ((u + v + 4) / (u + 1))
  let J_shift : ℕ → ℝ := fun n => ∫ θ in I n, angularIntegrand (u + 2) (v + 2) θ
  let J_uv : ℕ → ℝ := fun n => ∫ θ in I n, angularIntegrand u v θ
  have hrec : ∀ n : ℕ, J_uv n = g_val n + C * J_shift n := by
    intro n
    have hle : ε n ≤ π / 2 - ε n := by linarith [hε_sum n]
    have hstep1 := angular_ibp_step1 (u := u) hv (hε_pos n) (hε_pos n) (hε_sum n)
    have hstep2 := angular_ibp_step2 (v := v) hu (hε_pos n) (hε_pos n) (hε_sum n)
    have h_uv_eq : J_uv n = ∫ θ in (ε n)..(π / 2 - ε n), angularIntegrand u v θ := by
      dsimp only [J_uv, I]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have h_sh_eq : J_shift n = ∫ θ in (ε n)..(π / 2 - ε n), angularIntegrand (u + 2) (v + 2) θ := by
      dsimp only [J_shift, I]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    rw [h_uv_eq, h_sh_eq, hstep1, hstep2]
    dsimp only [g_val, C]
    ring
  have heps_tendsto : Tendsto ε atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hb_tendsto : Tendsto (fun n => π / 2 - ε n) atTop (nhds (π / 2)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub heps_tendsto
  have hg_tendsto : Tendsto g_val atTop (nhds 0) := by
    have hc_b : ∀ a : ℝ, 0 < a →
        Tendsto (fun n => cos (π / 2 - ε n) ^ a) atTop (nhds 0) := fun a ha => by
      have hcont := continuous_cos.rpow_const fun _ => Or.inr ha.le
      simpa only [Function.comp_def, cos_pi_div_two, zero_rpow ha.ne'] using
        hcont.continuousAt.tendsto.comp hb_tendsto
    have hs_0 : ∀ a : ℝ, 0 < a →
        Tendsto (fun n => sin (ε n) ^ a) atTop (nhds 0) := fun a ha => by
      have hcont := continuous_sin.rpow_const fun _ => Or.inr ha.le
      simpa only [Function.comp_def, sin_zero, zero_rpow ha.ne'] using
        hcont.continuousAt.tendsto.comp heps_tendsto
    have hs_b : ∀ a : ℝ, 0 ≤ a →
        Tendsto (fun n => sin (π / 2 - ε n) ^ a) atTop (nhds 1) := fun a ha => by
      have hcont := continuous_sin.rpow_const fun _ => Or.inr ha
      simpa only [Function.comp_def, sin_pi_div_two, one_rpow] using
        hcont.continuousAt.tendsto.comp hb_tendsto
    have hc_0 : ∀ a : ℝ, 0 ≤ a →
        Tendsto (fun n => cos (ε n) ^ a) atTop (nhds 1) := fun a ha => by
      have hcont := continuous_cos.rpow_const fun _ => Or.inr ha
      simpa only [Function.comp_def, cos_zero, one_rpow] using
        hcont.continuousAt.tendsto.comp heps_tendsto
    have hu1_pos : 0 < u + 1 := by linarith
    have hv1_pos : 0 < v + 1 := by linarith
    have hv3_pos : 0 < v + 3 := by linarith
    have ht1 : Tendsto (fun n => cos (π / 2 - ε n) ^ (u + 1) * sin (π / 2 - ε n) ^ (v + 1))
        atTop (nhds 0) := by
      simpa only [zero_mul] using (hc_b (u + 1) hu1_pos).mul (hs_b (v + 1) hv1_pos.le)
    have ht2 : Tendsto (fun n => cos (ε n) ^ (u + 1) * sin (ε n) ^ (v + 1)) atTop (nhds 0) := by
      simpa only [mul_zero] using (hc_0 (u + 1) hu1_pos.le).mul (hs_0 (v + 1) hv1_pos)
    have ht3 : Tendsto (fun n => -cos (π / 2 - ε n) ^ (u + 1) * sin (π / 2 - ε n) ^ (v + 3))
        atTop (nhds 0) := by
      simpa only [neg_zero, zero_mul] using
        (hc_b (u + 1) hu1_pos).neg.mul (hs_b (v + 3) hv3_pos.le)
    have ht4 : Tendsto (fun n => cos (ε n) ^ (u + 1) * sin (ε n) ^ (v + 3)) atTop (nhds 0) := by
      simpa only [mul_zero] using (hc_0 (u + 1) hu1_pos.le).mul (hs_0 (v + 3) hv3_pos)
    dsimp only [g_val]
    simpa only [sub_zero, zero_div, add_zero, mul_zero] using
      ((ht1.sub ht2).div_const (v + 1)).add
        (tendsto_const_nhds.mul ((ht3.add ht4).div_const (u + 1)))
  have hshift_int := angularIntegrand_shifted_integrableOn hu hv
  let L_shift : ℝ := ∫ θ in Set.Ioo 0 (π / 2), angularIntegrand (u + 2) (v + 2) θ
  have hshift_tendsto : Tendsto J_shift atTop (nhds L_shift) := by
    let f_sh : ℝ → ℝ := (Set.Ioo 0 (π / 2)).indicator (angularIntegrand (u + 2) (v + 2))
    have hf_int : Integrable f_sh := (integrable_indicator_iff measurableSet_Ioo).mpr hshift_int
    have hF_meas : ∀ n, AEStronglyMeasurable ((I n).indicator f_sh) volume :=
      fun n => hf_int.aestronglyMeasurable.indicator measurableSet_Icc
    have hF_bound : ∀ n, ∀ᵐ θ, ‖(I n).indicator f_sh θ‖ ≤ ‖f_sh θ‖ :=
      fun n => ae_of_all _ (fun θ => norm_indicator_le_norm_self f_sh θ)
    have hF_lim : ∀ᵐ θ, Tendsto (fun n => (I n).indicator f_sh θ) atTop (nhds (f_sh θ)) := by
      refine ae_of_all _ (fun θ => ?_)
      by_cases hθ : θ ∈ Set.Ioo 0 (π / 2)
      · have hθU : θ ∈ ⋃ n, I n := hI_union ▸ hθ
        rcases Set.mem_iUnion.mp hθU with ⟨N, hN⟩
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
        exact (Set.indicator_of_mem (hI_mono hn hN) f_sh).symm
      · have hzero : ∀ n, (I n).indicator f_sh θ = 0 :=
          fun n => Set.indicator_of_notMem (fun hn => hθ (hI_sub n hn)) f_sh
        have hf0 : f_sh θ = 0 := Set.indicator_of_notMem hθ _
        simp_rw [hzero, hf0]
        exact tendsto_const_nhds
    have hdct := tendsto_integral_of_dominated_convergence (fun θ => ‖f_sh θ‖) hF_meas
      hf_int.norm hF_bound hF_lim
    have hcongr_n : ∀ n, (∫ θ, (I n).indicator f_sh θ) = J_shift n := by
      intro n
      rw [integral_indicator measurableSet_Icc]
      refine setIntegral_congr_fun measurableSet_Icc (fun θ hθ => ?_)
      exact Set.indicator_of_mem (hI_sub n hθ) _
    have hcongr_lim : (∫ θ, f_sh θ) = L_shift := integral_indicator measurableSet_Ioo
    simpa only [hcongr_n, hcongr_lim] using hdct
  have hJ_uv_tendsto : Tendsto J_uv atTop (nhds (C * L_shift)) := by
    have h := hg_tendsto.add ((tendsto_const_nhds (x := C)).mul hshift_tendsto)
    simpa only [zero_add, ← hrec] using h
  have hENN_real : Tendsto (fun n => ENNReal.ofReal (J_uv n)) atTop
      (nhds (ENNReal.ofReal (C * L_shift))) :=
    ENNReal.tendsto_ofReal hJ_uv_tendsto
  have hEq_lint : ∀ n, ENNReal.ofReal (J_uv n) =
      ∫⁻ θ, (I n).indicator (fun θ => ENNReal.ofReal (angularIntegrand u v θ)) θ := by
    intro n
    have hint_n : IntegrableOn (angularIntegrand u v) (I n) :=
      ((continuousOn_angularIntegrand u v).mono (hI_sub n)).integrableOn_compact isCompact_Icc
    have hnn : 0 ≤ᵐ[volume.restrict (I n)] (angularIntegrand u v) :=
      (ae_restrict_mem measurableSet_Icc).mono (fun θ hθ => angularIntegrand_nonneg (hI_sub n hθ))
    exact ofReal_integral_eq_lintegral_ofReal hint_n hnn |>.trans
      (lintegral_indicator measurableSet_Icc _).symm
  have hF_meas : ∀ n : ℕ,
      AEMeasurable ((I n).indicator fun θ => ENNReal.ofReal (angularIntegrand u v θ)) volume := by
    intro n
    refine Measurable.aemeasurable ?_
    exact (ENNReal.measurable_ofReal.comp
      ((continuous_cos.measurable.pow_const u).mul
        (continuous_sin.measurable.pow_const v))).indicator measurableSet_Icc
  have hF_mono : ∀ᵐ θ, Monotone fun n =>
      (I n).indicator (fun θ => ENNReal.ofReal (angularIntegrand u v θ)) θ := by
    refine ae_of_all _ (fun θ m n hmn => ?_)
    dsimp only
    by_cases hm : θ ∈ I m
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hI_mono hmn hm)]
    · rw [Set.indicator_of_notMem hm]
      exact bot_le
  have hF_lim : ∀ᵐ θ,
      Tendsto (fun n => (I n).indicator (fun θ => ENNReal.ofReal (angularIntegrand u v θ)) θ)
        atTop (nhds ((Set.Ioo 0 (π / 2)).indicator
          (fun θ => ENNReal.ofReal (angularIntegrand u v θ)) θ)) := by
    refine ae_of_all _ (fun θ => ?_)
    by_cases hθ : θ ∈ Set.Ioo 0 (π / 2)
    · have hθU : θ ∈ ⋃ n, I n := hI_union ▸ hθ
      rcases Set.mem_iUnion.mp hθU with ⟨N, hN⟩
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
      dsimp only
      rw [Set.indicator_of_mem (hI_mono hn hN), Set.indicator_of_mem hθ]
    · have hzero : ∀ n, (I n).indicator (fun θ => ENNReal.ofReal (angularIntegrand u v θ)) θ = 0 :=
        fun n => Set.indicator_of_notMem (fun hn => hθ (hI_sub n hn)) _
      have h0 : (Set.Ioo 0 (π / 2)).indicator
          (fun θ => ENNReal.ofReal (angularIntegrand u v θ)) θ = 0 :=
        Set.indicator_of_notMem hθ _
      simp_rw [hzero, h0]
      exact tendsto_const_nhds
  have hENN_mct := lintegral_tendsto_of_tendsto_of_monotone hF_meas hF_mono hF_lim
  simp_rw [← hEq_lint] at hENN_mct
  have heq_lim := tendsto_nhds_unique hENN_mct hENN_real
  rw [lintegral_indicator measurableSet_Ioo] at heq_lim
  change angularLIntegral u v = ENNReal.ofReal (C * L_shift) at heq_lim
  rw [heq_lim]
  exact ENNReal.ofReal_lt_top

/-! ### Step 5: Radial Criterion, Main Theorems, and Exhaustions -/

private lemma radialLIntegral_lt_top {p q c : ℝ} (hc : 0 < c) (hlt : 1 / p + 1 / q < 1) :
    (∫⁻ r in Set.Ioi c, ENNReal.ofReal (r ^ (1 / p + 1 / q - 2))) < ⊤ := by
  have hint := integrableOn_Ioi_rpow_of_lt (a := 1 / p + 1 / q - 2) (c := c) (by linarith) hc
  have hfin := (hasFiniteIntegral_iff_norm _).mp hint.hasFiniteIntegral
  have hcongr : (∫⁻ r in Set.Ioi c, ENNReal.ofReal ‖r ^ (1 / p + 1 / q - 2)‖) =
      ∫⁻ r in Set.Ioi c, ENNReal.ofReal (r ^ (1 / p + 1 / q - 2)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    rw [Real.norm_of_nonneg (rpow_nonneg (hc.trans hr).le _)]
  rwa [← hcongr]

private lemma radialLIntegral_eq_top {p q c : ℝ} (hc : 0 < c) (hge : 1 ≤ 1 / p + 1 / q) :
    (∫⁻ r in Set.Ioi c, ENNReal.ofReal (r ^ (1 / p + 1 / q - 2))) = ⊤ := by
  have hnot := not_integrableOn_Ioi_rpow_of_neg_one_le (a := c) (s := 1 / p + 1 / q - 2)
    (by linarith)
  by_contra hlt
  rw [← ne_eq, ← lt_top_iff_ne_top] at hlt
  have hmeas : AEStronglyMeasurable (fun r : ℝ => r ^ (1 / p + 1 / q - 2))
      (volume.restrict (Set.Ioi c)) :=
    (measurable_id.pow_const _).aestronglyMeasurable
  have hint : IntegrableOn (fun r : ℝ => r ^ (1 / p + 1 / q - 2)) (Set.Ioi c) := by
    refine ⟨hmeas, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    have hcongr : (∫⁻ r in Set.Ioi c, ENNReal.ofReal ‖r ^ (1 / p + 1 / q - 2)‖) =
        ∫⁻ r in Set.Ioi c, ENNReal.ofReal (r ^ (1 / p + 1 / q - 2)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
      rw [Real.norm_of_nonneg (rpow_nonneg (hc.trans hr).le _)]
    rwa [hcongr]
  exact hnot hint

private lemma integrableOn_of_lt {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hlt : 1 / p + 1 / q < 1) :
    IntegrableOn (integrand p q) D := by
  rw [integrableOn_D_iff_lintegral_lt_top hp hq]
  have hsub : ∫⁻ z in D₁, ENNReal.ofReal (integrand p q z) ≤
      ∫⁻ z in E p q (rMin p q), ENNReal.ofReal (integrand p q z) :=
    lintegral_mono_set (D₁_subset_E_rMin hp hq)
  have hrMin := rMin_pos p q
  rw [lintegral_E_eq_factor hp hq hrMin] at hsub
  have hu : -1 < 2 / p - 1 := by linarith [div_pos two_pos hp]
  have hv : -1 < 2 / q - 1 := by linarith [div_pos two_pos hq]
  have htop :
      ENNReal.ofReal (2 / (p * q)) * angularLIntegral (2 / p - 1) (2 / q - 1) *
          ∫⁻ r in Set.Ioi (rMin p q), ENNReal.ofReal (r ^ (1 / p + 1 / q - 2)) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (angularLIntegral_lt_top hu hv))
      (radialLIntegral_lt_top hrMin hlt)
  exact hsub.trans_lt htop

private lemma not_integrableOn_of_ge {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hge : 1 ≤ 1 / p + 1 / q) :
    ¬ IntegrableOn (integrand p q) D := by
  rw [integrableOn_D_iff_lintegral_lt_top hp hq, not_lt, top_le_iff]
  have hsub : ∫⁻ z in E p q 2, ENNReal.ofReal (integrand p q z) ≤
      ∫⁻ z in D₁, ENNReal.ofReal (integrand p q z) :=
    lintegral_mono_set (E_two_subset_D₁ hp hq)
  rw [lintegral_E_eq_factor hp hq zero_lt_two, radialLIntegral_eq_top zero_lt_two hge] at hsub
  have hc_pos : ENNReal.ofReal (2 / (p * q)) * angularLIntegral (2 / p - 1) (2 / q - 1) ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (angularLIntegral_pos (2 / p - 1) (2 / q - 1)).ne'
  rw [ENNReal.mul_top hc_pos] at hsub
  exact top_unique hsub

private lemma tendsto_exhausting_of_lt {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hlt : 1 / p + 1 / q < 1) {Ω_n : ℕ → Set (ℝ × ℝ)} (h_mono : Monotone Ω_n)
    (h_meas : ∀ n, MeasurableSet (Ω_n n)) (h_sub : ∀ n, Ω_n n ⊆ D) (h_union : ⋃ n, Ω_n n = D) :
    Tendsto (fun n => ∫ z in Ω_n n, integrand p q z)
      atTop (nhds (∫ z in D, integrand p q z)) := by
  let g : ℝ × ℝ → ℝ := D.indicator (integrand p q)
  have hf_int : IntegrableOn (integrand p q) D := integrableOn_of_lt hp hq hlt
  have hg_int : Integrable g := (integrable_indicator_iff measurableSet_D).mpr hf_int
  have hF_meas : ∀ n, AEStronglyMeasurable ((Ω_n n).indicator g) volume :=
    fun n => hg_int.aestronglyMeasurable.indicator (h_meas n)
  have hF_bound : ∀ n, ∀ᵐ z, ‖(Ω_n n).indicator g z‖ ≤ ‖g z‖ :=
    fun n => ae_of_all _ (fun z => norm_indicator_le_norm_self g z)
  have hF_lim : ∀ᵐ z, Tendsto (fun n => (Ω_n n).indicator g z) atTop (nhds (g z)) := by
    refine ae_of_all _ (fun z => ?_)
    by_cases hz : z ∈ D
    · have hzU : z ∈ ⋃ n, Ω_n n := h_union ▸ hz
      rcases Set.mem_iUnion.mp hzU with ⟨N, hN⟩
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
      exact (Set.indicator_of_mem (h_mono hn hN) g).symm
    · have hzero : ∀ n, (Ω_n n).indicator g z = 0 :=
        fun n => Set.indicator_of_notMem (fun hn => hz (h_sub n hn)) g
      have hg0 : g z = 0 := Set.indicator_of_notMem hz (integrand p q)
      simp_rw [hzero, hg0]
      exact tendsto_const_nhds
  have hdct := tendsto_integral_of_dominated_convergence (fun z => ‖g z‖) hF_meas hg_int.norm
    hF_bound hF_lim
  have hcongr_n : ∀ n, (∫ z, (Ω_n n).indicator g z) = ∫ z in Ω_n n, integrand p q z := by
    intro n
    rw [integral_indicator (h_meas n)]
    refine setIntegral_congr_fun (h_meas n) (fun z hz => ?_)
    exact Set.indicator_of_mem (h_sub n hz) (integrand p q)
  have hcongr_lim : (∫ z, g z) = ∫ z in D, integrand p q z := integral_indicator measurableSet_D
  simpa only [hcongr_n, hcongr_lim] using hdct

private def sqBox (R : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (-R) R ×ˢ Set.Icc (-R) R

private lemma integrableOn_D_inter_sqBox {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (R : ℝ) :
    IntegrableOn (integrand p q) (D ∩ sqBox R) := by
  have hcomp : IsCompact (D ∩ sqBox R) :=
    (isCompact_Icc.prod isCompact_Icc).inter_left isClosed_D
  exact ((continuousOn_integrand hp hq).mono Set.inter_subset_left).integrableOn_compact hcomp

private lemma box_lower_bound {p q R : ℝ} (hp : 0 < p) (hq : 0 < q) (hge : 1 ≤ 1 / p + 1 / q)
    (hR : max ((2 : ℝ) ^ (1 / p)) ((2 : ℝ) ^ (1 / q)) + 1 ≤ R) :
    (8 / (p * q)) * (angularLIntegral (2 / p - 1) (2 / q - 1)).toReal *
        Real.log (min (R ^ p) (R ^ q) / 2) ≤
      ∫ z in D ∩ sqBox R, integrand p q z := by
  have h2p_pos : 0 < (2 : ℝ) ^ (1 / p) := rpow_pos_of_pos zero_lt_two _
  have h2q_pos : 0 < (2 : ℝ) ^ (1 / q) := rpow_pos_of_pos zero_lt_two _
  have hR_pos : 0 < R := by linarith [le_max_left ((2 : ℝ) ^ (1 / p)) ((2 : ℝ) ^ (1 / q))]
  have hR_gt_p : (2 : ℝ) ^ (1 / p) < R := by
    linarith [le_max_left ((2 : ℝ) ^ (1 / p)) ((2 : ℝ) ^ (1 / q))]
  have hR_gt_q : (2 : ℝ) ^ (1 / q) < R := by
    linarith [le_max_right ((2 : ℝ) ^ (1 / p)) ((2 : ℝ) ^ (1 / q))]
  have h2_lt_Rp : 2 < R ^ p := by
    have hpow := rpow_lt_rpow h2p_pos.le hR_gt_p hp
    rwa [← rpow_mul zero_le_two, one_div_mul_cancel hp.ne', rpow_one] at hpow
  have h2_lt_Rq : 2 < R ^ q := by
    have hpow := rpow_lt_rpow h2q_pos.le hR_gt_q hq
    rwa [← rpow_mul zero_le_two, one_div_mul_cancel hq.ne', rpow_one] at hpow
  let cR : ℝ := min (R ^ p) (R ^ q)
  have hcR_gt : 2 < cR := lt_min h2_lt_Rp h2_lt_Rq
  have him_sub : T p q '' (Set.Ioo 2 cR ×ˢ Set.Ioo 0 (π / 2)) ⊆ D₁ ∩ sqBox R := by
    rintro z ⟨⟨r, θ⟩, ⟨⟨hr2, hrc⟩, hθ⟩, rfl⟩
    have hr_pos : 0 < r := lt_trans zero_lt_two hr2
    have hcos_pos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    have hsin_pos : 0 < sin θ := sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩
    have hE2 : T p q (r, θ) ∈ E p q 2 := by
      have hposT := T_pos (p := p) (q := q) hr_pos hθ
      have hen := T_energy hp.ne' hq.ne' hr_pos hθ
      exact ⟨hposT.1, hposT.2, by rw [hen]; exact hr2.le⟩
    have hD1 : T p q (r, θ) ∈ D₁ := E_two_subset_D₁ hp hq hE2
    have hx_le : (T p q (r, θ)).1 ≤ R := by
      dsimp only [T]
      have hr_le : r ^ (1 / p) ≤ R := by
        have h1 : r ^ (1 / p) ≤ (R ^ p) ^ (1 / p) :=
          rpow_le_rpow hr_pos.le (hrc.le.trans (min_le_left _ _)) (by positivity)
        rwa [← rpow_mul hR_pos.le, mul_one_div_cancel hp.ne', rpow_one] at h1
      have hcos_le : cos θ ^ (2 / p) ≤ 1 := by
        simpa only [one_rpow] using rpow_le_rpow hcos_pos.le (cos_le_one θ) (by positivity)
      calc
        r ^ (1 / p) * cos θ ^ (2 / p) ≤ R * 1 :=
          mul_le_mul hr_le hcos_le (rpow_nonneg hcos_pos.le _) hR_pos.le
        _ = R := mul_one R
    have hy_le : (T p q (r, θ)).2 ≤ R := by
      dsimp only [T]
      have hr_le : r ^ (1 / q) ≤ R := by
        have h1 : r ^ (1 / q) ≤ (R ^ q) ^ (1 / q) :=
          rpow_le_rpow hr_pos.le (hrc.le.trans (min_le_right _ _)) (by positivity)
        rwa [← rpow_mul hR_pos.le, mul_one_div_cancel hq.ne', rpow_one] at h1
      have hsin_le : sin θ ^ (2 / q) ≤ 1 := by
        simpa only [one_rpow] using rpow_le_rpow hsin_pos.le (sin_le_one θ) (by positivity)
      calc
        r ^ (1 / q) * sin θ ^ (2 / q) ≤ R * 1 :=
          mul_le_mul hr_le hsin_le (rpow_nonneg hsin_pos.le _) hR_pos.le
        _ = R := mul_one R
    have hposT := T_pos (p := p) (q := q) hr_pos hθ
    exact ⟨hD1, ⟨⟨by linarith [hposT.1], hx_le⟩, ⟨by linarith [hposT.2], hy_le⟩⟩⟩
  have hlog_eq :
      ENNReal.ofReal (Real.log (cR / 2)) ≤
        ∫⁻ r in Set.Ioo 2 cR, ENNReal.ofReal (r ^ (1 / p + 1 / q - 2)) := by
    have hmono :
        ∫⁻ r in Set.Ioo 2 cR, ENNReal.ofReal r⁻¹ ≤
          ∫⁻ r in Set.Ioo 2 cR, ENNReal.ofReal (r ^ (1 / p + 1 / q - 2)) := by
      refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ (fun r hr => ?_))
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← rpow_neg_one r]
      exact rpow_le_rpow_of_exponent_le (by linarith [hr.1]) (by linarith)
    have hinv : ∫⁻ r in Set.Ioo 2 cR, ENNReal.ofReal r⁻¹ = ENNReal.ofReal (Real.log (cR / 2)) := by
      have hcont : ContinuousOn (fun r : ℝ => r⁻¹) (Set.Icc 2 cR) :=
        continuousOn_inv₀.mono (fun r hr => ne_of_gt (by linarith [hr.1]))
      have hint_inv : IntegrableOn (fun r : ℝ => r⁻¹) (Set.Ioo 2 cR) :=
        hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo 2 cR)] (fun r : ℝ => r⁻¹) :=
        (ae_restrict_mem measurableSet_Ioo).mono (fun r hr => inv_nonneg.mpr (by linarith [hr.1]))
      have h0 : (0 : ℝ) ∉ Set.uIcc 2 cR := by
        rw [Set.uIcc_of_le hcR_gt.le]
        intro h
        linarith [h.1]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_inv hnn, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hcR_gt.le, integral_inv h0]
    exact hinv.symm.trans_le hmono
  have hu : -1 < 2 / p - 1 := by linarith [div_pos two_pos hp]
  have hv : -1 < 2 / q - 1 := by linarith [div_pos two_pos hq]
  have hF_ne_top : angularLIntegral (2 / p - 1) (2 / q - 1) ≠ ⊤ :=
    (angularLIntegral_lt_top hu hv).ne
  have hF_nn : 0 ≤ (angularLIntegral (2 / p - 1) (2 / q - 1)).toReal := ENNReal.toReal_nonneg
  have hsym := lintegral_D_inter_eq_four_mul_D₁_inter p q (S := sqBox R)
    (measurableSet_Icc.prod measurableSet_Icc)
    (fun z hz => ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩)
    (fun z hz => ⟨hz.1, ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩⟩)
  have hfac := lintegral_T_image_prod hp hq (S := Set.Ioo 2 cR) measurableSet_Ioo
    (fun _ hr => lt_trans zero_lt_two hr.1)
  have hmono_box :
      4 * ∫⁻ z in T p q '' (Set.Ioo 2 cR ×ˢ Set.Ioo 0 (π / 2)), ENNReal.ofReal (integrand p q z) ≤
        ∫⁻ z in D ∩ sqBox R, ENNReal.ofReal (integrand p q z) := by
    rw [hsym]
    exact mul_le_mul_of_nonneg_left (lintegral_mono_set him_sub) bot_le
  have hleft :
      ENNReal.ofReal
          ((8 / (p * q)) * (angularLIntegral (2 / p - 1) (2 / q - 1)).toReal *
            Real.log (cR / 2)) ≤
        4 * ∫⁻ z in T p q '' (Set.Ioo 2 cR ×ˢ Set.Ioo 0 (π / 2)),
          ENNReal.ofReal (integrand p q z) := by
    rw [hfac]
    have h4eq :
        (4 : ℝ≥0∞) *
            (ENNReal.ofReal (2 / (p * q)) * angularLIntegral (2 / p - 1) (2 / q - 1) *
              ∫⁻ r in Set.Ioo 2 cR, ENNReal.ofReal (r ^ (1 / p + 1 / q - 2))) =
          ENNReal.ofReal ((8 / (p * q)) * (angularLIntegral (2 / p - 1) (2 / q - 1)).toReal) *
            ∫⁻ r in Set.Ioo 2 cR, ENNReal.ofReal (r ^ (1 / p + 1 / q - 2)) := by
      have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
      rw [← mul_assoc, ← mul_assoc, h4, ← ENNReal.ofReal_mul (by norm_num)]
      nth_rw 1 [← ENNReal.ofReal_toReal hF_ne_top]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring
    rw [h4eq, ENNReal.ofReal_mul (mul_nonneg (by positivity) hF_nn)]
    gcongr
  have hrhs_int := integrableOn_D_inter_sqBox hp hq R
  have hrhs_nn : 0 ≤ᵐ[volume.restrict (D ∩ sqBox R)] (integrand p q) :=
    ae_of_all _ (integrand_nonneg p q)
  have hcomb :
      ENNReal.ofReal
          ((8 / (p * q)) * (angularLIntegral (2 / p - 1) (2 / q - 1)).toReal *
            Real.log (cR / 2)) ≤
        ENNReal.ofReal (∫ z in D ∩ sqBox R, integrand p q z) := by
    rw [ofReal_integral_eq_lintegral_ofReal hrhs_int hrhs_nn]
    exact hleft.trans hmono_box
  have hbox_nn : 0 ≤ ∫ z in D ∩ sqBox R, integrand p q z :=
    integral_nonneg (integrand_nonneg p q)
  exact (ENNReal.ofReal_le_ofReal_iff hbox_nn).mp hcomb

private lemma tendsto_box_of_ge {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hge : 1 ≤ 1 / p + 1 / q) :
    Tendsto (fun R : ℝ => ∫ z in D ∩ sqBox R, integrand p q z) atTop atTop := by
  have hu : -1 < 2 / p - 1 := by linarith [div_pos two_pos hp]
  have hv : -1 < 2 / q - 1 := by linarith [div_pos two_pos hq]
  have hF_pos : 0 < (angularLIntegral (2 / p - 1) (2 / q - 1)).toReal :=
    ENNReal.toReal_pos (angularLIntegral_pos _ _).ne' (angularLIntegral_lt_top hu hv).ne
  have hc_top : Tendsto (fun R : ℝ => min (R ^ p) (R ^ q) / 2) atTop atTop := by
    refine Tendsto.atTop_div_const zero_lt_two (tendsto_atTop.mpr (fun M => ?_))
    filter_upwards [(tendsto_rpow_atTop hp).eventually_ge_atTop M,
      (tendsto_rpow_atTop hq).eventually_ge_atTop M] with R hRp hRq
    exact le_min hRp hRq
  have hlog_top :
      Tendsto
        (fun R : ℝ =>
          (8 / (p * q)) * (angularLIntegral (2 / p - 1) (2 / q - 1)).toReal *
            Real.log (min (R ^ p) (R ^ q) / 2))
        atTop atTop :=
    (Real.tendsto_log_atTop.comp hc_top).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop
    (eventually_atTop.mpr ⟨max ((2 : ℝ) ^ (1 / p)) ((2 : ℝ) ^ (1 / q)) + 1, fun R hR => ?_⟩)
    hlog_top
  exact box_lower_bound hp hq hge hR

private def l1Annulus (R : ℝ) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | 1 ≤ |z.1| + |z.2| ∧ |z.1| + |z.2| ≤ R}

private lemma tendsto_l1_of_ge {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hge : 1 ≤ 1 / p + 1 / q) :
    Tendsto (fun R : ℝ => ∫ z in l1Annulus R, integrand p q z) atTop atTop := by
  have hbox : Tendsto (fun R : ℝ => ∫ z in D ∩ sqBox (R / 2), integrand p q z) atTop atTop :=
    (tendsto_box_of_ge hp hq hge).comp (tendsto_id.atTop_div_const zero_lt_two)
  refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨0, fun R _ => ?_⟩) hbox
  have hsub : D ∩ sqBox (R / 2) ⊆ l1Annulus R := by
    rintro ⟨x, y⟩ ⟨hD, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have hax : |x| ≤ R / 2 := abs_le.mpr ⟨hx1, hx2⟩
    have hay : |y| ≤ R / 2 := abs_le.mpr ⟨hy1, hy2⟩
    exact ⟨hD, by linarith⟩
  have hl1_sub : l1Annulus R ⊆ D ∩ sqBox R := by
    rintro ⟨x, y⟩ ⟨hD, hR1⟩
    have hax : |x| ≤ R := le_trans (le_add_of_nonneg_right (abs_nonneg y)) hR1
    have hay : |y| ≤ R := le_trans (le_add_of_nonneg_left (abs_nonneg x)) hR1
    exact ⟨hD, ⟨abs_le.mp hax, abs_le.mp hay⟩⟩
  have hl1_int : IntegrableOn (integrand p q) (l1Annulus R) :=
    (integrableOn_D_inter_sqBox hp hq R).mono_set hl1_sub
  have hnn : 0 ≤ᵐ[volume.restrict (l1Annulus R)] (integrand p q) :=
    ae_of_all _ (integrand_nonneg p q)
  exact setIntegral_mono_set hl1_int hnn (Eventually.of_forall hsub)

end Problem4164

/-! ### Public Theorems (Primary `ℝ × ℝ` Cartesian Form) -/

/-- Demidovich Problem 4164 (`1 / p + 1 / q < 1`, integrability): for `p > 0`, `q > 0` with
`1 / p + 1 / q < 1`, `1 / (|x| ^ p + |y| ^ q)` is `IntegrableOn` `{(x, y) | 1 ≤ |x| + |y|}`. -/
public theorem integrableOn_problem4164_of_lt
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hlt : 1 / p + 1 / q < 1) :
    IntegrableOn (fun z : ℝ × ℝ => 1 / (|z.1| ^ p + |z.2| ^ q))
      {z : ℝ × ℝ | 1 ≤ |z.1| + |z.2|} :=
  Problem4164.integrableOn_of_lt hp hq hlt

/-- Demidovich Problem 4164 (`1 ≤ 1 / p + 1 / q`, non-integrability): for `p > 0`, `q > 0` with
`1 ≤ 1 / p + 1 / q`, `1 / (|x| ^ p + |y| ^ q)` is not `IntegrableOn` `{(x, y) | 1 ≤ |x| + |y|}`. -/
public theorem not_integrableOn_problem4164_of_ge
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hge : 1 ≤ 1 / p + 1 / q) :
    ¬ IntegrableOn (fun z : ℝ × ℝ => 1 / (|z.1| ^ p + |z.2| ^ q))
        {z : ℝ × ℝ | 1 ≤ |z.1| + |z.2|} :=
  Problem4164.not_integrableOn_of_ge hp hq hge

/-- Demidovich Problem 4164 (convergence iff `1 / p + 1 / q < 1`): for `p > 0`, `q > 0`,
`IntegrableOn (fun z => 1 / (|z.1| ^ p + |z.2| ^ q)) {z | 1 ≤ |z.1| + |z.2|}`
holds iff `1 / p + 1 / q < 1`. -/
public theorem integrableOn_problem4164_iff
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun z : ℝ × ℝ => 1 / (|z.1| ^ p + |z.2| ^ q))
        {z : ℝ × ℝ | 1 ≤ |z.1| + |z.2|} ↔ 1 / p + 1 / q < 1 :=
  ⟨fun hint => by
    by_contra hge
    exact not_integrableOn_problem4164_of_ge hp hq (not_lt.mp hge) hint,
   fun hlt => integrableOn_problem4164_of_lt hp hq hlt⟩

/-- Demidovich Problem 4164 (`1 / p + 1 / q < 1`, monotone exhausting-sequence convergence):
for any monotone sequence `Ω_n` of measurable subsets of `D = {z | 1 ≤ |z.1| + |z.2|}` with
`⋃ n, Ω_n n = D`, `∫ z in Ω_n n, 1 / (|z.1|^p + |z.2|^q)` converges to `∫ z in D, ...`. -/
public theorem tendsto_integral_exhausting_problem4164
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hlt : 1 / p + 1 / q < 1)
    {Ω_n : ℕ → Set (ℝ × ℝ)} (h_mono : Monotone Ω_n) (h_meas : ∀ n, MeasurableSet (Ω_n n))
    (h_sub : ∀ n, Ω_n n ⊆ {z : ℝ × ℝ | 1 ≤ |z.1| + |z.2|})
    (h_union : ⋃ n, Ω_n n = {z : ℝ × ℝ | 1 ≤ |z.1| + |z.2|}) :
    Tendsto (fun n => ∫ z in Ω_n n, 1 / (|z.1| ^ p + |z.2| ^ q))
      atTop (nhds (∫ z in {z : ℝ × ℝ | 1 ≤ |z.1| + |z.2|}, 1 / (|z.1| ^ p + |z.2| ^ q))) :=
  Problem4164.tendsto_exhausting_of_lt hp hq hlt h_mono h_meas h_sub h_union

/-- Demidovich Problem 4164 (`1 ≤ 1 / p + 1 / q`, square exhaustion divergence):
along `D ∩ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)`,
`∫ z in D ∩ (Icc (-R) R ×ˢ Icc (-R) R), 1 / (|z.1| ^ p + |z.2| ^ q) → +∞` as `R → +∞`. -/
public theorem tendsto_box_integral_problem4164_of_ge
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hge : 1 ≤ 1 / p + 1 / q) :
    Tendsto
      (fun R : ℝ =>
        ∫ z in {z : ℝ × ℝ | 1 ≤ |z.1| + |z.2|} ∩ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R),
          1 / (|z.1| ^ p + |z.2| ^ q))
      atTop atTop :=
  Problem4164.tendsto_box_of_ge hp hq hge

/-- Discrete square exhaustion divergence for `1 ≤ 1 / p + 1 / q` along `R = (n : ℝ) + 1`. -/
public theorem tendsto_box_integral_nat_problem4164_of_ge
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hge : 1 ≤ 1 / p + 1 / q) :
    Tendsto
      (fun n : ℕ =>
        ∫ z in {z : ℝ × ℝ | 1 ≤ |z.1| + |z.2|} ∩
            (Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ
              Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)),
          1 / (|z.1| ^ p + |z.2| ^ q))
      atTop atTop :=
  (tendsto_box_integral_problem4164_of_ge hp hq hge).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Demidovich Problem 4164 (`1 ≤ 1 / p + 1 / q`, `ℓ¹`-annulus exhaustion divergence):
along `{z | 1 ≤ |z.1| + |z.2| ∧ |z.1| + |z.2| ≤ R}`, the integral tends to `+∞` as `R → +∞`. -/
public theorem tendsto_l1_integral_problem4164_of_ge
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hge : 1 ≤ 1 / p + 1 / q) :
    Tendsto
      (fun R : ℝ =>
        ∫ z in {z : ℝ × ℝ | 1 ≤ |z.1| + |z.2| ∧ |z.1| + |z.2| ≤ R},
          1 / (|z.1| ^ p + |z.2| ^ q))
      atTop atTop :=
  Problem4164.tendsto_l1_of_ge hp hq hge

/-- Discrete `ℓ¹`-annulus exhaustion divergence for `1 ≤ 1 / p + 1 / q` along `R = (n : ℝ) + 1`. -/
public theorem tendsto_l1_integral_nat_problem4164_of_ge
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hge : 1 ≤ 1 / p + 1 / q) :
    Tendsto
      (fun n : ℕ =>
        ∫ z in {z : ℝ × ℝ | 1 ≤ |z.1| + |z.2| ∧ |z.1| + |z.2| ≤ (n : ℝ) + 1},
          1 / (|z.1| ^ p + |z.2| ^ q))
      atTop atTop :=
  (tendsto_l1_integral_problem4164_of_ge hp hq hge).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-! ### Optional `EuclideanSpace ℝ (Fin 2)` Equivalence -/

namespace Problem4164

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

private lemma euc2ToCart_symm_preimage_D :
    euc2ToCart.symm ⁻¹' {v : EuclideanSpace ℝ (Fin 2) | 1 ≤ |v 0| + |v 1|} = D := by
  ext ⟨x, y⟩
  rcases euc2ToCart_symm_coords x y with ⟨h0, h1⟩
  simpa only [Set.mem_preimage, D, Set.mem_ofPred_eq] using
    show 1 ≤ |euc2ToCart.symm (x, y) 0| + |euc2ToCart.symm (x, y) 1| ↔ 1 ≤ |x| + |y| by
      rw [h0, h1]

end Problem4164

/-- `EuclideanSpace ℝ (Fin 2)` equivalence for Demidovich Problem 4164:
`IntegrableOn (fun v => 1 / (|v 0| ^ p + |v 1| ^ q)) {v | 1 ≤ |v 0| + |v 1|} ↔`
`1 / p + 1 / q < 1`. -/
public theorem integrableOn_problem4164_euclidean_iff
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 2) => 1 / (|v 0| ^ p + |v 1| ^ q))
        {v : EuclideanSpace ℝ (Fin 2) | 1 ≤ |v 0| + |v 1|} ↔ 1 / p + 1 / q < 1 := by
  have hmp :
      IntegrableOn (fun v : EuclideanSpace ℝ (Fin 2) => 1 / (|v 0| ^ p + |v 1| ^ q))
          {v : EuclideanSpace ℝ (Fin 2) | 1 ≤ |v 0| + |v 1|} ↔
        IntegrableOn (fun z : ℝ × ℝ => 1 / (|z.1| ^ p + |z.2| ^ q)) Problem4164.D := by
    have hpre := (Problem4164.mp_euc2ToCart.symm.integrableOn_comp_preimage
      Problem4164.euc2ToCart.symm.measurableEmbedding
      (f := fun v : EuclideanSpace ℝ (Fin 2) => 1 / (|v 0| ^ p + |v 1| ^ q))
      (s := {v : EuclideanSpace ℝ (Fin 2) | 1 ≤ |v 0| + |v 1|})).symm
    have hcongr :
        (fun z : ℝ × ℝ => (fun v : EuclideanSpace ℝ (Fin 2) => 1 / (|v 0| ^ p + |v 1| ^ q))
          (Problem4164.euc2ToCart.symm z)) =
        fun z : ℝ × ℝ => 1 / (|z.1| ^ p + |z.2| ^ q) := by
      ext ⟨x, y⟩
      rcases Problem4164.euc2ToCart_symm_coords x y with ⟨h0, h1⟩
      dsimp only
      rw [h0, h1]
    rw [Problem4164.euc2ToCart_symm_preimage_D] at hpre
    simpa only [Function.comp_def, hcongr] using hpre
  exact hmp.trans (integrableOn_problem4164_iff hp hq)
