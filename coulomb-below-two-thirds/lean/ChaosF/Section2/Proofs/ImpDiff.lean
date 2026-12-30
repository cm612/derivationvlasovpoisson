module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section2.Proofs.ImpDet

/-! # Part F, Section 2: differences of the rows of the two cut-offs (file ImpDiff)

The mean-field terms of the rows cancel in the difference of two cut-offs, so the difference of the
rows is a sum over the sources of `charge N • (K_d - K_r)`.  `rd_rows` bounds its time integral over
`uIoc a b` by the sum of the integrals of `charge N * ‖K_d - K_r‖` over the sources, after clamping. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset
open scoped ENNReal

lemma rd_real_int {g : ℝ → ℝ} (hg : Measurable g) (x y : ℝ) {C : ℝ} (hC : ∀ u, ‖g u‖ ≤ C) :
    IntegrableOn g (uIoc x y) := by
  refine Measure.integrableOn_of_bounded (M := C) ?_ hg.aestronglyMeasurable (ae_of_all _ fun u => hC u)
  simp only [Set.uIoc]
  exact measure_Ioc_lt_top.ne

/-- The mean-field terms cancel in the difference of two rows. -/
lemma rd_rows_sub {N : ℕ} (Kd Kr : Pos → Pos) (f : ℝ → Phase → ℝ) (u : ℝ) (Z : Config N)
    (S : Finset (Fin N)) (i : Fin N) :
    outRow Kd f u Z S i - outRow Kr f u Z S i =
      ∑ k ∈ S.erase i, charge N • (Kd ((Z i).1 - (Z k).1) - Kr ((Z i).1 - (Z k).1)) := by
  unfold outRow
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_sub]
  abel

lemma rd_charge_nonneg (N : ℕ) : 0 ≤ charge N := by
  unfold charge
  positivity

/-- Measurability of the clamped separation of two sources. -/
lemma rd_sep_cont {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T)
    (hb : b ∈ Icc (0 : ℝ) T) {N : ℕ} (Z : Config N) (i k : Fin N) :
    Continuous (fun u => (φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1) :=
  (continuous_fst.comp (ro_phi_cont hφ hpad ha hb (Z i))).sub
    (continuous_fst.comp (ro_phi_cont hφ hpad ha hb (Z k)))

/-- Each clamped source term `charge N * ‖K_d - K_r‖` is measurable and bounded. -/
lemma rd_term_meas {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) {ε d r : ℝ} (hε : 0 < ε) (hd : 0 < d) (hr : 0 < r)
    {N : ℕ} (Z : Config N) (i k : Fin N) :
    Measurable (fun u => charge N * ‖outForce χ ζ ε d ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)
      - outForce χ ζ ε r ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)‖) := by
  have hc := rd_sep_cont hφ hpad ha hb Z i k
  have h1 := (xt_out_meas hχ hζ hε d).comp hc.measurable
  have h2 := (xt_out_meas hχ hζ hε r).comp hc.measurable
  exact measurable_const.mul ((h1.sub h2).norm)

lemma rd_term_bound {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d r : ℝ} (hε : 0 < ε)
    (hd : 0 < d) (hr : 0 < r) {N : ℕ} (u : ℝ) (X Y : Pos) :
    ‖charge N * ‖outForce χ ζ ε d X - outForce χ ζ ε r Y‖‖ ≤ charge N * (16 / d ^ 2 + 16 / r ^ 2) := by
  have hq := rd_charge_nonneg N
  rw [Real.norm_of_nonneg (mul_nonneg hq (norm_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ hq
  calc ‖outForce χ ζ ε d X - outForce χ ζ ε r Y‖ ≤ ‖outForce χ ζ ε d X‖ + ‖outForce χ ζ ε r Y‖ :=
        norm_sub_le _ _
    _ ≤ 16 / d ^ 2 + 16 / r ^ 2 :=
        add_le_add (xt_out_le hχ hζ hε hd X).2 (xt_out_le hχ hζ hε hr Y).2

/-- The difference of two cut-off rows at the clamped time, integrated over `uIoc a b`, is bounded by the
sum over the sources of the integrals of `charge N * ‖K_d - K_r‖` at the unclamped time. -/
theorem rd_rows {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad Cf cf : ℝ}
    {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T)
    {ε d r : ℝ} (hε : 0 < ε) (hd : 0 < d) (hr : 0 < r) {N : ℕ} (Z : Config N) (S : Finset (Fin N)) (i : Fin N) :
    ∫ u in uIoc a b, ‖outRow (outForce χ ζ ε d) f (ro_cl a b u) (fun j => φ (ro_cl a b u) a (Z j)) S i
        - outRow (outForce χ ζ ε r) f (ro_cl a b u) (fun j => φ (ro_cl a b u) a (Z j)) S i‖ ≤
      ∑ k ∈ univ.filter (fun k => k ≠ i), ∫ u in uIoc a b,
        charge N * ‖outForce χ ζ ε d ((φ u a (Z i)).1 - (φ u a (Z k)).1)
          - outForce χ ζ ε r ((φ u a (Z i)).1 - (φ u a (Z k)).1)‖ := by
  have hpad := hf.pad_pos
  -- pointwise bound by the sum of the clamped source terms
  have hpt : ∀ u, ‖outRow (outForce χ ζ ε d) f (ro_cl a b u) (fun j => φ (ro_cl a b u) a (Z j)) S i
        - outRow (outForce χ ζ ε r) f (ro_cl a b u) (fun j => φ (ro_cl a b u) a (Z j)) S i‖ ≤
      ∑ k ∈ S.erase i, charge N * ‖outForce χ ζ ε d ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)
          - outForce χ ζ ε r ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)‖ := by
    intro u
    rw [rd_rows_sub]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rd_charge_nonneg N)]
  -- integrability of the clamped source terms on `uIoc a b`
  have hint : ∀ k ∈ S.erase i, IntegrableOn (fun u => charge N * ‖outForce χ ζ ε d
      ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)
      - outForce χ ζ ε r ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)‖) (uIoc a b) :=
    fun k _ => rd_real_int (rd_term_meas hχ hζ hφ hpad ha hb hε hd hr Z i k) a b
      (fun u => rd_term_bound hχ hζ hε hd hr u _ _)
  have hsum : IntegrableOn (fun u => ∑ k ∈ S.erase i, charge N * ‖outForce χ ζ ε d
      ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)
      - outForce χ ζ ε r ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)‖) (uIoc a b) :=
    integrable_finsetSum _ hint
  calc ∫ u in uIoc a b, ‖outRow (outForce χ ζ ε d) f (ro_cl a b u) (fun j => φ (ro_cl a b u) a (Z j)) S i
        - outRow (outForce χ ζ ε r) f (ro_cl a b u) (fun j => φ (ro_cl a b u) a (Z j)) S i‖
      ≤ ∫ u in uIoc a b, ∑ k ∈ S.erase i, charge N * ‖outForce χ ζ ε d
          ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)
          - outForce χ ζ ε r ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)‖ :=
        integral_mono_of_nonneg (ae_of_all _ fun u => norm_nonneg _) hsum (ae_of_all _ hpt)
    _ = ∑ k ∈ S.erase i, ∫ u in uIoc a b, charge N * ‖outForce χ ζ ε d
          ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)
          - outForce χ ζ ε r ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)‖ :=
        integral_finsetSum _ hint
    _ = ∑ k ∈ S.erase i, ∫ u in uIoc a b, charge N * ‖outForce χ ζ ε d
          ((φ u a (Z i)).1 - (φ u a (Z k)).1) - outForce χ ζ ε r ((φ u a (Z i)).1 - (φ u a (Z k)).1)‖ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        refine setIntegral_congr_fun measurableSet_uIoc fun u hu => ?_
        rw [ro_id (uIoc_subset_uIcc hu)]
    _ ≤ ∑ k ∈ univ.filter (fun k => k ≠ i), ∫ u in uIoc a b,
          charge N * ‖outForce χ ζ ε d ((φ u a (Z i)).1 - (φ u a (Z k)).1)
            - outForce χ ζ ε r ((φ u a (Z i)).1 - (φ u a (Z k)).1)‖ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => ?_
        · intro k hk
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact hk.1
        · exact integral_nonneg fun u => mul_nonneg (rd_charge_nonneg N) (norm_nonneg _)

/-- One summand of the terminal row: the far-source kernel at the time `u`, with the source `z0` fixed. -/
noncomputable def rdU {N : ℕ} (ℓ : ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b u : ℝ) (K : Pos → Pos)
    (z0 z : Phase) : Pos :=
  if ℓ < ‖(φ b a z0).1 - (φ b a z).1‖ then charge N • K ((φ u a z0).1 - (φ u a z).1) else 0

lemma rdU_sub_le {N : ℕ} (ℓ : ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b u : ℝ) (Kd Kr : Pos → Pos)
    (z0 z : Phase) :
    ‖rdU (N := N) ℓ φ a b u Kd z0 z - rdU (N := N) ℓ φ a b u Kr z0 z‖ ≤
      charge N * ‖Kd ((φ u a z0).1 - (φ u a z).1) - Kr ((φ u a z0).1 - (φ u a z).1)‖ := by
  unfold rdU
  split_ifs
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (rd_charge_nonneg N)]
  · rw [sub_zero, norm_zero]
    exact mul_nonneg (rd_charge_nonneg N) (norm_nonneg _)

lemma rdU_meas {N : ℕ} (ℓ : ℝ) {φ : ℝ → ℝ → Phase → Phase} {a b u : ℝ} (K : Pos → Pos) (hK : Measurable K)
    (z0 : Phase) (hcb : Continuous (fun z => φ b a z)) (hcu : Continuous (fun z => φ u a z)) :
    Measurable (rdU (N := N) ℓ φ a b u K z0) := by
  have hset : MeasurableSet {z : Phase | ℓ < ‖(φ b a z0).1 - (φ b a z).1‖} :=
    measurableSet_lt measurable_const
      ((continuous_const.sub (continuous_fst.comp hcb)).norm).measurable
  have hmap : Measurable (fun z : Phase => (φ u a z0).1 - (φ u a z).1) :=
    (continuous_const.sub (continuous_fst.comp hcu)).measurable
  have hval : Measurable (fun z : Phase => charge N • K ((φ u a z0).1 - (φ u a z).1)) :=
    (hK.comp hmap).const_smul (charge N)
  exact Measurable.ite hset hval measurable_const

lemma rd_uIoc_real (a b : ℝ) : volume.real (uIoc a b) = |b - a| := by
  unfold Measure.real
  rw [Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- The mean-field difference of two kernels, bounded by `q` times the integral of the pointwise bound. -/
lemma rd_mean_bound {μ : Measure Phase} [IsProbabilityMeasure μ] {F G : Phase → Pos} {Ψ : Phase → ℝ}
    {q BF BG BΨ C : ℝ} (hq : 0 ≤ q) (hF : Measurable F) (hG : Measurable G) (hΨ : Measurable Ψ)
    (hΨ0 : ∀ z, 0 ≤ Ψ z) (hFB : ∀ z, ‖F z‖ ≤ BF) (hGB : ∀ z, ‖G z‖ ≤ BG) (hΨB : ∀ z, ‖Ψ z‖ ≤ BΨ)
    (hdiff : ∀ z, ‖F z - G z‖ ≤ q * Ψ z) (hΨint : ∫ z, Ψ z ∂μ ≤ C) :
    ‖(∫ z, F z ∂μ) - ∫ z, G z ∂μ‖ ≤ q * C := by
  have iF : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable BF (ae_of_all _ hFB)
  have iG : Integrable G μ := Integrable.of_bound hG.aestronglyMeasurable BG (ae_of_all _ hGB)
  have iΨ : Integrable Ψ μ := Integrable.of_bound hΨ.aestronglyMeasurable BΨ (ae_of_all _ hΨB)
  rw [← integral_sub iF iG]
  calc ‖∫ z, (F z - G z) ∂μ‖ ≤ ∫ z, ‖F z - G z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, q * Ψ z ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun z => norm_nonneg _) (iΨ.const_mul q) (ae_of_all _ hdiff)
    _ = q * ∫ z, Ψ z ∂μ := integral_const_mul _ _
    _ ≤ q * C := mul_le_mul_of_nonneg_left hΨint hq

lemma rdU_bound {N : ℕ} (ℓ : ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b u : ℝ) (K : Pos → Pos) {B : ℝ}
    (hK : ∀ v, ‖K v‖ ≤ B) (hB : 0 ≤ B) (z0 z : Phase) : ‖rdU (N := N) ℓ φ a b u K z0 z‖ ≤ charge N * B := by
  unfold rdU
  split_ifs
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rd_charge_nonneg N)]
    exact mul_le_mul_of_nonneg_left (hK _) (rd_charge_nonneg N)
  · rw [norm_zero]
    exact mul_nonneg (rd_charge_nonneg N) hB

/-- The difference of two cut-off rows at the terminal restriction, integrated over `uIoc a b`. -/
theorem rd_term {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad Cf cf : ℝ}
    {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {a b ℓ : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T)
    {ε d r : ℝ} (hε : 0 < ε) (hd : 0 < d) (hr : 0 < r) {N : ℕ} (hN : 0 < N) (Z : Config N)
    (S : Finset (Fin N)) (i : Fin N) {Cn : ℝ} (hCn0 : 0 ≤ Cn)
    (hNear : ∀ u, ∀ x : Pos, ∫ z', ‖outForce χ ζ ε d (x - (φ (ro_cl a b u) a z').1)
        - outForce χ ζ ε r (x - (φ (ro_cl a b u) a z').1)‖ ∂(RepulsiveChaos.markLaw f a) ≤ Cn * r) :
    ∫ u in uIoc a b, ‖outRowTerminal (outForce χ ζ ε d) f φ a b ℓ (ro_cl a b u) Z S i
        - outRowTerminal (outForce χ ζ ε r) f φ a b ℓ (ro_cl a b u) Z S i‖ ≤
      ∑ k ∈ univ.filter (fun k => k ≠ i), (∫ u in uIoc a b,
        charge N * ‖outForce χ ζ ε d ((φ u a (Z i)).1 - (φ u a (Z k)).1)
          - outForce χ ζ ε r ((φ u a (Z i)).1 - (φ u a (Z k)).1)‖) + Cn * r * |b - a| := by
  have hpad := hf.pad_pos
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (dns_markLaw_facts hf.toDensData a (iv_mem hpad ha)).1
  have hcb : Continuous (fun z => φ b a z) := ir_cont_z hφ (iv_mem hpad ha) (iv_mem hpad hb)
  have hcur : ∀ u, Continuous (fun z => φ (ro_cl a b u) a z) := fun u =>
    ir_cont_z hφ (iv_mem hpad ha) (iv_mem hpad (ro_mem_Icc ha hb u))
  have hKd : Measurable (outForce χ ζ ε d) := xt_out_meas hχ hζ hε d
  have hKr : Measurable (outForce χ ζ ε r) := xt_out_meas hχ hζ hε r
  have hcardN : ((S.erase i).card : ℝ) ≤ N := by
    have := Finset.card_le_univ (S.erase i)
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  -- pointwise bound
  have hpt : ∀ u, ‖outRowTerminal (outForce χ ζ ε d) f φ a b ℓ (ro_cl a b u) Z S i
        - outRowTerminal (outForce χ ζ ε r) f φ a b ℓ (ro_cl a b u) Z S i‖ ≤
      ∑ k ∈ S.erase i, charge N * ‖outForce χ ζ ε d ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)
          - outForce χ ζ ε r ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)‖ + Cn * r := by
    intro u
    have e : outRowTerminal (outForce χ ζ ε d) f φ a b ℓ (ro_cl a b u) Z S i
        - outRowTerminal (outForce χ ζ ε r) f φ a b ℓ (ro_cl a b u) Z S i =
        ∑ k ∈ S.erase i, ((rdU (N := N) ℓ φ a b (ro_cl a b u) (outForce χ ζ ε d) (Z i) (Z k)
          - rdU (N := N) ℓ φ a b (ro_cl a b u) (outForce χ ζ ε r) (Z i) (Z k))
          - ((∫ z', rdU (N := N) ℓ φ a b (ro_cl a b u) (outForce χ ζ ε d) (Z i) z'
              ∂(RepulsiveChaos.markLaw f a)) - ∫ z', rdU (N := N) ℓ φ a b (ro_cl a b u) (outForce χ ζ ε r) (Z i) z'
              ∂(RepulsiveChaos.markLaw f a))) := by
      show (∑ k ∈ S.erase i, (rdU (N := N) ℓ φ a b (ro_cl a b u) (outForce χ ζ ε d) (Z i) (Z k)
          - ∫ z', rdU (N := N) ℓ φ a b (ro_cl a b u) (outForce χ ζ ε d) (Z i) z'
              ∂(RepulsiveChaos.markLaw f a))) - (∑ k ∈ S.erase i, (rdU (N := N) ℓ φ a b (ro_cl a b u)
          (outForce χ ζ ε r) (Z i) (Z k) - ∫ z', rdU (N := N) ℓ φ a b (ro_cl a b u) (outForce χ ζ ε r) (Z i) z'
              ∂(RepulsiveChaos.markLaw f a))) = _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      abel
    rw [e]
    have hu := ro_mem_Icc ha hb u
    set x := (φ (ro_cl a b u) a (Z i)).1 with hx
    have hmap : Measurable (fun z : Pos => x) := measurable_const
    have hmapz : Measurable (fun z : Phase => x - (φ (ro_cl a b u) a z).1) :=
      (continuous_const.sub (continuous_fst.comp (hcur u))).measurable
    have hΨm : Measurable (fun z : Phase => ‖outForce χ ζ ε d (x - (φ (ro_cl a b u) a z).1)
        - outForce χ ζ ε r (x - (φ (ro_cl a b u) a z).1)‖) :=
      (((hKd.comp hmapz).sub (hKr.comp hmapz))).norm
    have hΨB : ∀ z : Phase, ‖‖outForce χ ζ ε d (x - (φ (ro_cl a b u) a z).1)
        - outForce χ ζ ε r (x - (φ (ro_cl a b u) a z).1)‖‖ ≤ 16 / d ^ 2 + 16 / r ^ 2 := by
      intro z
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add (xt_out_le hχ hζ hε hd _).2 (xt_out_le hχ hζ hε hr _).2)
    have hM : ‖(∫ z', rdU (N := N) ℓ φ a b (ro_cl a b u) (outForce χ ζ ε d) (Z i) z'
          ∂(RepulsiveChaos.markLaw f a)) - ∫ z', rdU (N := N) ℓ φ a b (ro_cl a b u) (outForce χ ζ ε r) (Z i) z'
          ∂(RepulsiveChaos.markLaw f a)‖ ≤ charge N * (Cn * r) :=
      rd_mean_bound (μ := RepulsiveChaos.markLaw f a) (rd_charge_nonneg N)
        (rdU_meas ℓ (N := N) (outForce χ ζ ε d) hKd (Z i) hcb (hcur u))
        (rdU_meas ℓ (N := N) (outForce χ ζ ε r) hKr (Z i) hcb (hcur u))
        hΨm (fun z => norm_nonneg _)
        (fun z => rdU_bound (N := N) ℓ φ a b (ro_cl a b u) (outForce χ ζ ε d)
          (fun v => (xt_out_le hχ hζ hε hd v).2) (by positivity) (Z i) z)
        (fun z => rdU_bound (N := N) ℓ φ a b (ro_cl a b u) (outForce χ ζ ε r)
          (fun v => (xt_out_le hχ hζ hε hr v).2) (by positivity) (Z i) z)
        hΨB
        (fun z => rdU_sub_le ℓ φ a b (ro_cl a b u) _ _ (Z i) z)
        (hNear u x)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => (norm_sub_le _ _).trans
      (add_le_add (rdU_sub_le ℓ φ a b (ro_cl a b u) _ _ (Z i) (Z k)) le_rfl)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    refine add_le_add le_rfl ?_
    calc ((S.erase i).card : ℝ) * ‖(∫ z', rdU (N := N) ℓ φ a b (ro_cl a b u) (outForce χ ζ ε d) (Z i) z'
          ∂(RepulsiveChaos.markLaw f a)) - ∫ z', rdU (N := N) ℓ φ a b (ro_cl a b u) (outForce χ ζ ε r) (Z i) z'
          ∂(RepulsiveChaos.markLaw f a)‖
        ≤ (N : ℝ) * ‖(∫ z', rdU (N := N) ℓ φ a b (ro_cl a b u) (outForce χ ζ ε d) (Z i) z'
          ∂(RepulsiveChaos.markLaw f a)) - ∫ z', rdU (N := N) ℓ φ a b (ro_cl a b u) (outForce χ ζ ε r) (Z i) z'
          ∂(RepulsiveChaos.markLaw f a)‖ := mul_le_mul_of_nonneg_right hcardN (norm_nonneg _)
      _ ≤ (N : ℝ) * (charge N * (Cn * r)) := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
      _ = Cn * r := by
          unfold charge
          rw [← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
  -- integration over `uIoc a b`
  have hint : ∀ k ∈ S.erase i, IntegrableOn (fun u => charge N * ‖outForce χ ζ ε d
      ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)
      - outForce χ ζ ε r ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)‖) (uIoc a b) :=
    fun k _ => rd_real_int (rd_term_meas hχ hζ hφ hpad ha hb hε hd hr Z i k) a b
      (fun u => rd_term_bound hχ hζ hε hd hr u _ _)
  have hsumI : IntegrableOn (fun u => ∑ k ∈ S.erase i, charge N * ‖outForce χ ζ ε d
      ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)
      - outForce χ ζ ε r ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)‖) (uIoc a b) :=
    integrable_finsetSum _ hint
  have hconst : IntegrableOn (fun _ : ℝ => Cn * r) (uIoc a b) :=
    integrableOn_const (by simp only [Set.uIoc]; exact measure_Ioc_lt_top.ne)
  have hconv : ∀ k ∈ S.erase i, (∫ u in uIoc a b, charge N * ‖outForce χ ζ ε d
      ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)
      - outForce χ ζ ε r ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)‖) =
      ∫ u in uIoc a b, charge N * ‖outForce χ ζ ε d ((φ u a (Z i)).1 - (φ u a (Z k)).1)
        - outForce χ ζ ε r ((φ u a (Z i)).1 - (φ u a (Z k)).1)‖ := fun k _ =>
    setIntegral_congr_fun measurableSet_uIoc fun u hu => by rw [ro_id (uIoc_subset_uIcc hu)]
  calc ∫ u in uIoc a b, ‖outRowTerminal (outForce χ ζ ε d) f φ a b ℓ (ro_cl a b u) Z S i
        - outRowTerminal (outForce χ ζ ε r) f φ a b ℓ (ro_cl a b u) Z S i‖
      ≤ ∫ u in uIoc a b, (∑ k ∈ S.erase i, charge N * ‖outForce χ ζ ε d
          ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)
          - outForce χ ζ ε r ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)‖ + Cn * r) :=
        integral_mono_of_nonneg (ae_of_all _ fun u => norm_nonneg _) (hsumI.add hconst) (ae_of_all _ hpt)
    _ = (∑ k ∈ S.erase i, ∫ u in uIoc a b, charge N * ‖outForce χ ζ ε d
          ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)
          - outForce χ ζ ε r ((φ (ro_cl a b u) a (Z i)).1 - (φ (ro_cl a b u) a (Z k)).1)‖) + Cn * r * |b - a| := by
        rw [integral_add hsumI hconst, integral_finsetSum _ hint, setIntegral_const, rd_uIoc_real, smul_eq_mul]
        ring
    _ = (∑ k ∈ S.erase i, ∫ u in uIoc a b, charge N * ‖outForce χ ζ ε d ((φ u a (Z i)).1 - (φ u a (Z k)).1)
          - outForce χ ζ ε r ((φ u a (Z i)).1 - (φ u a (Z k)).1)‖) + Cn * r * |b - a| := by
        rw [Finset.sum_congr rfl hconv]
    _ ≤ ∑ k ∈ univ.filter (fun k => k ≠ i), (∫ u in uIoc a b, charge N * ‖outForce χ ζ ε d
          ((φ u a (Z i)).1 - (φ u a (Z k)).1) - outForce χ ζ ε r ((φ u a (Z i)).1 - (φ u a (Z k)).1)‖)
          + Cn * r * |b - a| := by
        refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => ?_) le_rfl
        · intro k hk
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact hk.1
        · exact integral_nonneg fun u => mul_nonneg (rd_charge_nonneg N) (norm_nonneg _)

end ChaosF.Proofs
