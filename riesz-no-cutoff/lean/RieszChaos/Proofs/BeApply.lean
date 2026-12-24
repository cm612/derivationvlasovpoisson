module

public import RieszChaos.Proofs.BeApplyQT
public import RieszChaos.Proofs.BeStaticSpec
public import RieszChaos.Setting.Measures

/-!
# The static error bound `be_static`

Builds the `BsData` structure for the velocity-gradient kernel `Q` (with `g = ∇_vQ`,
`Kf = K(x - x')`, `Ks = K^s_δ(x - x')`, `E = E(x)`, `QT = ∫ Q T`, `P0 = ∫∫ Q T`) and combines
`bs_err_spec` with `bs_rate` to obtain the `N^(-1/8)` bound for the Vlasov-Riesz error `beErr`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {δ : ℝ}

/-- The static error functional `𝓔_s[Q](Z)` on the configuration `Z = (z_1, …, z_N)`. -/
noncomputable def beErr (α : ℝ) (f : ℝ → Phase → ℝ) (s : ℝ) (Q : Phase → Phase → ℝ) (N : ℕ)
    (Z : Config N) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * ((∑ i : Fin N, ∑ j : Fin N,
      if i ≠ j then inner ℝ (beG Q (Z i) (Z j))
        (rieszKernel α ((Z i).1 - (Z j).1) - (2 : ℝ) • rieszField α f s (Z i).1) else 0)
    + ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then
        inner ℝ (beG Q (Z i) (Z j)) (rieszKernel α ((Z i).1 - (Z k).1) - rieszField α f s (Z i).1)
      else 0)
  + ∫ p : Phase × Phase, Q p.1 p.2 * linearisedKernel α f s p.1 p.2
      ∂((vlasovMeasure f s).prod (vlasovMeasure f s))
  + (N : ℝ)⁻¹ * ∑ j : Fin N, ∑ k : Fin N,
      if j ≠ k then ∫ w : Phase, Q (Z j) w * linearisedKernel α f s w (Z k) ∂(vlasovMeasure f s)
      else 0

/-- An `ite` on a fixed proposition preserves measurability. -/
theorem be_meas_ite_prop {Y : Type*} [MeasurableSpace Y] {F : Y → ℝ} (hF : Measurable F)
    (P : Prop) [Decidable P] : Measurable (fun y => if P then F y else 0) := by
  by_cases hP : P
  · simp only [hP, if_true]; exact hF
  · simp only [hP, if_false]; exact measurable_const

/-- Measurability of the static error functional of a `BsData`. -/
theorem bs_err_meas (S : BsData μ δ) (N : ℕ) : Measurable (bsErr S N) := by
  have hc : ∀ i j : Fin N, Measurable (fun ω : Fin N → X => (ω i, ω j)) := fun i j =>
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hg : ∀ i j : Fin N, Measurable (fun ω : Fin N → X => S.g (ω i) (ω j)) := fun i j =>
    S.hmeas_g.comp (hc i j)
  have hK : ∀ i j : Fin N, Measurable (fun ω : Fin N → X => S.Kf (ω i) (ω j)) := fun i j =>
    S.hmeas_Kf.comp (hc i j)
  have hE : ∀ i : Fin N, Measurable (fun ω : Fin N → X => S.E (ω i)) := fun i =>
    S.hmeas_E.comp (measurable_pi_apply i)
  have hQT : ∀ i j : Fin N, Measurable (fun ω : Fin N → X => S.QT (ω i) (ω j)) := fun i j =>
    S.hmeas_QT.comp (hc i j)
  have h1 : ∀ i j : Fin N, Measurable (fun ω : Fin N → X =>
      inner ℝ (S.g (ω i) (ω j)) (S.Kf (ω i) (ω j) - (2 : ℝ) • S.E (ω i))) := fun i j =>
    (hg i j).inner ((hK i j).sub ((hE i).const_smul (2 : ℝ)))
  have h2 : ∀ i j k : Fin N, Measurable (fun ω : Fin N → X =>
      inner ℝ (S.g (ω i) (ω j)) (S.Kf (ω i) (ω k) - S.E (ω i))) := fun i j k =>
    (hg i j).inner ((hK i k).sub (hE i))
  have e : bsErr S N = fun ω : Fin N → X => ((N : ℝ) ^ 2)⁻¹ * ((∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then inner ℝ (S.g (ω i) (ω j)) (S.Kf (ω i) (ω j) - (2 : ℝ) • S.E (ω i)) else 0)
      + ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then
          inner ℝ (S.g (ω i) (ω j)) (S.Kf (ω i) (ω k) - S.E (ω i)) else 0)
      + S.P0 + (N : ℝ)⁻¹ * ∑ j : Fin N, ∑ k : Fin N, if j ≠ k then S.QT (ω j) (ω k) else 0 :=
    funext (bs_err_spec S N)
  rw [e]
  refine ((measurable_const.mul ((Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => be_meas_ite_prop (h1 i j) _).add
    (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      Finset.measurable_sum _ fun k _ => be_meas_ite_prop (h2 i j k) _))).add
    measurable_const).add (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      Finset.measurable_sum _ fun k _ => be_meas_ite_prop (hQT j k) _))

/-- Integrability of a function of a `BsData` error from its pointwise bound. -/
theorem bs_err_integrable (S : BsData μ δ) (N : ℕ) (hN : 2 ≤ N) :
    Integrable (bsErr S N) (Measure.pi fun _ : Fin N => μ) :=
  (bs_Bnd_int S N).mono' (bs_err_meas S N).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact be_pt_bound S N hN ω)

/-- The Riesz kernel is integrable on `μ ⊗ μ` against bounded `L¹` rows (Bochner form). -/
theorem be_prod_of_row {ν : Measure Phase} [IsProbabilityMeasure ν] {G : Phase → Phase → ℝ}
    (hGm : Measurable (fun p : Phase × Phase => G p.1 p.2))
    (hG0 : ∀ p : Phase × Phase, 0 ≤ G p.1 p.2) {M : ℝ}
    (hrow : ∀ x : Phase, Integrable (G x) ν ∧ ∫ y, G x y ∂ν ≤ M) :
    Integrable (fun p : Phase × Phase => G p.1 p.2) (ν.prod ν) := by
  refine be_integrable_prod_of_row (G := fun x y : Phase => G x y) hGm
    (M := ENNReal.ofReal M) ENNReal.ofReal_ne_top (fun x => ?_)
  have h1 : ∀ y : Phase, ‖G x y‖ = G x y := fun y => Real.norm_of_nonneg (hG0 (x, y))
  simp only [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal (hrow x).1
    (Filter.Eventually.of_forall fun y => hG0 (x, y))]
  exact ENNReal.ofReal_le_ofReal (hrow x).2

/-- `K - K^s = K^b` pointwise. -/
theorem be_Kb_eq (α δ : ℝ) (u : Pos) :
    rieszKernel α u - bkKs α δ u = bkKb α δ u := by
  rw [bk_split α δ u]; abel

theorem be_Kb_sq_eq (α δ : ℝ) (x z : Phase) :
    ‖rieszKernel α (x.1 - z.1) - bkKs α δ (x.1 - z.1)‖ ^ 2 = ‖bkKb α δ (x.1 - z.1)‖ ^ 2 := by
  rw [be_Kb_eq]

theorem be_meas_Kf (α : ℝ) :
    Measurable (fun p : Phase × Phase => rieszKernel α (p.1.1 - p.2.1)) :=
  (pr_rieszKernel_measurable α).comp
    ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))

theorem be_meas_Ks (α δ : ℝ) :
    Measurable (fun p : Phase × Phase => bkKs α δ (p.1.1 - p.2.1)) :=
  (be_measurable_bkKs α δ).comp
    ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))

/-- Product of two real measurable functions on a general measurable space. -/
theorem be_mul_meas {β : Type*} [MeasurableSpace β] {u v : β → ℝ} (hu : Measurable u)
    (hv : Measurable v) : Measurable (fun b => u b * v b) :=
  hu.mul hv

theorem be_meas_QT {α T : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ} (h : BaseProfile α T f) (hs : s ∈ profileTimeInterval T)
    {Q : Phase → Phase → ℝ} (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) :
    Measurable (fun p : Phase × Phase => ∫ w, Q p.1 w * linearisedKernel α f s w p.2
      ∂(vlasovMeasure f s)) := by
  have hq : Measurable (fun q : (Phase × Phase) × Phase => Q q.1.1 q.2) :=
    hQ.continuous.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hg : Measurable (fun q : (Phase × Phase) × Phase => ((q.2, q.1.2) : Phase × Phase)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hl : Measurable (fun q : (Phase × Phase) × Phase =>
      linearisedKernel α f s q.2 q.1.2) :=
    Measurable.comp (g := fun p : Phase × Phase => linearisedKernel α f s p.1 p.2)
      (f := fun q : (Phase × Phase) × Phase => ((q.2, q.1.2) : Phase × Phase))
      (pr_linK_measurable h hs) hg
  have hF : Measurable (fun q : (Phase × Phase) × Phase =>
      Q q.1.1 q.2 * linearisedKernel α f s q.2 q.1.2) := be_mul_meas hq hl
  have hsm : StronglyMeasurable (fun q : (Phase × Phase) × Phase =>
      Q q.1.1 q.2 * linearisedKernel α f s q.2 q.1.2) := hF.stronglyMeasurable
  have key : StronglyMeasurable (fun x : Phase × Phase =>
      ∫ w, Q x.1 w * linearisedKernel α f s w x.2 ∂(vlasovMeasure f s)) :=
    hsm.integral_prod_right' (ν := vlasovMeasure f s)
  exact key.measurable

theorem be_Ks_row {α T : ℝ} {f : ℝ → Phase → ℝ} {δ : ℝ} {s : ℝ} (h : BaseProfile α T f) (hα : IsRieszExponent α)
    (hα2 : α ≤ 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hs : s ∈ profileTimeInterval T) {A : ℝ}
    (hKs : ∀ x : Pos, Integrable (fun w : Phase => ‖bkKs α δ (x - w.1)‖) (vlasovMeasure f s) ∧
      ∫ w, ‖bkKs α δ (x - w.1)‖ ∂(vlasovMeasure f s) ≤ A * δ) (x : Phase) :
    Integrable (fun z : Phase => bkKs α δ (x.1 - z.1)) (vlasovMeasure f s) :=
  be_integrable_of_norm ((be_measurable_bkKs α δ).comp
      (measurable_const.sub measurable_fst)).aestronglyMeasurable (hKs x.1).1

theorem be_Ks_col {α : ℝ} {f : ℝ → Phase → ℝ} {δ : ℝ} {s : ℝ} {A : ℝ}
    (hKs : ∀ x : Pos, Integrable (fun w : Phase => ‖bkKs α δ (x - w.1)‖) (vlasovMeasure f s) ∧
      ∫ w, ‖bkKs α δ (x - w.1)‖ ∂(vlasovMeasure f s) ≤ A * δ) (z : Phase) :
    Integrable (fun x : Phase => bkKs α δ (x.1 - z.1)) (vlasovMeasure f s) :=
  be_integrable_of_norm ((be_measurable_bkKs α δ).comp
      (measurable_fst.sub measurable_const)).aestronglyMeasurable
    ((hKs z.1).1.congr (Filter.Eventually.of_forall fun x => be_bkKs_norm_comm α δ z.1 x.1))

theorem be_Ks_col_bound {α : ℝ} {f : ℝ → Phase → ℝ} {δ : ℝ} {s : ℝ} {A : ℝ}
    (hKs : ∀ x : Pos, Integrable (fun w : Phase => ‖bkKs α δ (x - w.1)‖) (vlasovMeasure f s) ∧
      ∫ w, ‖bkKs α δ (x - w.1)‖ ∂(vlasovMeasure f s) ≤ A * δ) (z : Phase) :
    ∫ x : Phase, ‖bkKs α δ (x.1 - z.1)‖ ∂(vlasovMeasure f s) ≤ A * δ := by
  calc ∫ x : Phase, ‖bkKs α δ (x.1 - z.1)‖ ∂(vlasovMeasure f s)
      = ∫ x : Phase, ‖bkKs α δ (z.1 - x.1)‖ ∂(vlasovMeasure f s) :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => be_bkKs_norm_comm α δ x.1 z.1)
    _ ≤ A * δ := (hKs z.1).2

theorem be_Kb_row {α : ℝ} {f : ℝ → Phase → ℝ} {δ : ℝ} {s : ℝ} {Bk : ℝ}
    (hKb : ∀ x : Pos, Integrable (fun w : Phase => ‖bkKb α δ (x - w.1)‖ ^ 2) (vlasovMeasure f s) ∧
      ∫ w, ‖bkKb α δ (x - w.1)‖ ^ 2 ∂(vlasovMeasure f s) ≤ Bk * δ⁻¹) (x : Phase) :
    Integrable (fun z : Phase => ‖rieszKernel α (x.1 - z.1) - bkKs α δ (x.1 - z.1)‖ ^ 2)
      (vlasovMeasure f s) := by
  simp_rw [be_Kb_sq_eq]
  exact (hKb x.1).1

theorem be_Kb_col {α : ℝ} {f : ℝ → Phase → ℝ} {δ : ℝ} {s : ℝ} {Bk : ℝ}
    (hKb : ∀ x : Pos, Integrable (fun w : Phase => ‖bkKb α δ (x - w.1)‖ ^ 2) (vlasovMeasure f s) ∧
      ∫ w, ‖bkKb α δ (x - w.1)‖ ^ 2 ∂(vlasovMeasure f s) ≤ Bk * δ⁻¹) (z : Phase) :
    Integrable (fun x : Phase => ‖rieszKernel α (x.1 - z.1) - bkKs α δ (x.1 - z.1)‖ ^ 2)
      (vlasovMeasure f s) := by
  simp_rw [be_Kb_sq_eq]
  exact (hKb z.1).1.congr (Filter.Eventually.of_forall fun x => by
    show ‖bkKb α δ (z.1 - x.1)‖ ^ 2 = ‖bkKb α δ (x.1 - z.1)‖ ^ 2
    rw [be_bkKb_norm_comm α δ z.1 x.1])

theorem be_Kb_row_bound {α : ℝ} {f : ℝ → Phase → ℝ} {δ : ℝ} {s : ℝ} {Bk : ℝ} (hδ0 : 0 < δ)
    (hKb : ∀ x : Pos, Integrable (fun w : Phase => ‖bkKb α δ (x - w.1)‖ ^ 2) (vlasovMeasure f s) ∧
      ∫ w, ‖bkKb α δ (x - w.1)‖ ^ 2 ∂(vlasovMeasure f s) ≤ Bk * δ⁻¹) (x : Phase) :
    ∫ z : Phase, ‖rieszKernel α (x.1 - z.1) - bkKs α δ (x.1 - z.1)‖ ^ 2 ∂(vlasovMeasure f s)
      ≤ Bk / δ := by
  simp_rw [be_Kb_sq_eq]
  rw [div_eq_mul_inv]
  exact (hKb x.1).2

theorem be_Kb_col_bound {α : ℝ} {f : ℝ → Phase → ℝ} {δ : ℝ} {s : ℝ} {Bk : ℝ}
    (hKb : ∀ x : Pos, Integrable (fun w : Phase => ‖bkKb α δ (x - w.1)‖ ^ 2) (vlasovMeasure f s) ∧
      ∫ w, ‖bkKb α δ (x - w.1)‖ ^ 2 ∂(vlasovMeasure f s) ≤ Bk * δ⁻¹) (z : Phase) :
    ∫ x : Phase, ‖rieszKernel α (x.1 - z.1) - bkKs α δ (x.1 - z.1)‖ ^ 2 ∂(vlasovMeasure f s)
      ≤ Bk / δ := by
  simp_rw [be_Kb_sq_eq]
  rw [div_eq_mul_inv]
  calc ∫ x : Phase, ‖bkKb α δ (x.1 - z.1)‖ ^ 2 ∂(vlasovMeasure f s)
      = ∫ x : Phase, ‖bkKb α δ (z.1 - x.1)‖ ^ 2 ∂(vlasovMeasure f s) :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => by
          show ‖bkKb α δ (x.1 - z.1)‖ ^ 2 = ‖bkKb α δ (z.1 - x.1)‖ ^ 2
          rw [be_bkKb_norm_comm α δ x.1 z.1])
    _ ≤ Bk * δ⁻¹ := (hKb z.1).2

theorem be_QTB {α T : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ} (h : BaseProfile α T f) (hα : IsRieszExponent α)
    (hs : s ∈ profileTimeInterval T) {Q : Phase → Phase → ℝ} {C : ℝ}
    (hQb : ∀ z z' : Phase, |Q z z'| ≤ C) (hC : 0 ≤ C) {Bsc Ce Kr Kp : ℝ} (hBsc0 : 0 ≤ Bsc)
    (hB : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bsc) (hCe0 : 0 ≤ Ce)
    (hCe : ∀ x : Pos, ‖rieszField α f s x‖ ≤ Ce) (hKr0 : 0 ≤ Kr) (hKp0 : 0 ≤ Kp)
    (hKr : ∀ x : Pos, Integrable (fun w : Phase => ‖rieszKernel α (w.1 - x)‖) (vlasovMeasure f s) ∧
      ∫ w, ‖rieszKernel α (w.1 - x)‖ ∂(vlasovMeasure f s) ≤ Kr) (x y : Phase) :
    |∫ w, Q x w * linearisedKernel α f s w y ∂(vlasovMeasure f s)|
      ≤ C * Bsc * (Kr + Kp + 2 * Ce) := by
  rw [← Real.norm_eq_abs]
  refine (be_QT_abs h hα hs hQb hC hBsc0 hB hCe hKr x y).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC hBsc0))
  linarith

theorem be_P0B {α T : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ} (h : BaseProfile α T f) (hα : IsRieszExponent α)
    (hs : s ∈ profileTimeInterval T) {Q : Phase → Phase → ℝ} {C : ℝ}
    (hQb : ∀ z z' : Phase, |Q z z'| ≤ C) (hC : 0 ≤ C) {Bsc Ce Kr Kp : ℝ} (hBsc0 : 0 ≤ Bsc)
    (hB : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bsc) (hCe0 : 0 ≤ Ce)
    (hCe : ∀ x : Pos, ‖rieszField α f s x‖ ≤ Ce) (hKr0 : 0 ≤ Kr) (hKp0 : 0 ≤ Kp)
    (hKp : ∫ p : Phase × Phase, ‖rieszKernel α (p.1.1 - p.2.1)‖
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤ Kp) :
    |∫ p : Phase × Phase, Q p.1 p.2 * linearisedKernel α f s p.1 p.2
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s))| ≤ C * Bsc * (Kr + Kp + 2 * Ce) := by
  rw [← Real.norm_eq_abs]
  refine (be_P0_abs h hα hs hQb hC hBsc0 hB hCe hKp).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC hBsc0))
  linarith

theorem be_hI2 {α T : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ} (h : BaseProfile α T f) (hα : IsRieszExponent α)
    (hs : s ∈ profileTimeInterval T) {Q : Phase → Phase → ℝ}
    (hsymm : ∀ z z' : Phase, Q z z' = Q z' z)
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {C : ℝ}
    (hQb : ∀ z z' : Phase, |Q z z'| ≤ C) (hQg : ∀ z z' : Phase, ‖beG Q z z'‖ ≤ C)
    (z z' : Phase) :
    ∫ w, inner ℝ (beG Q w z) (rieszKernel α (w.1 - z'.1) - rieszField α f s w.1)
        ∂(vlasovMeasure f s)
      = -∫ w, Q z w * linearisedKernel α f s w z' ∂(vlasovMeasure f s) := by
  rw [be_pair_ibp h hα hs hQ hQb hQg z z']
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => by
    show Q w z * linearisedKernel α f s w z' = Q z w * linearisedKernel α f s w z'
    rw [hsymm w z])

/-- The `BsData` structure for the velocity-gradient kernel `Q` at time `s`. -/
noncomputable def be_bsData {α T : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ} {Q : Phase → Phase → ℝ}
    {C δ Ce Bsc Kr Kp A Bk : ℝ} [IsProbabilityMeasure (vlasovMeasure f s)]
    (h : BaseProfile α T f) (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hs : s ∈ profileTimeInterval T) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsymm : ∀ z z' : Phase, Q z z' = Q z' z)
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2))
    (hC : 0 ≤ C) (hQb : ∀ z z' : Phase, |Q z z'| ≤ C) (hQg : ∀ z z' : Phase, ‖beG Q z z'‖ ≤ C)
    (hcent : ∀ z : Phase, ∫ z', Q z z' ∂(vlasovMeasure f s) = 0)
    (hCe0 : 0 ≤ Ce) (hCe : ∀ x : Pos, ‖rieszField α f s x‖ ≤ Ce)
    (hBsc0 : 0 ≤ Bsc) (hB : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bsc)
    (hKr0 : 0 ≤ Kr)
    (hKr : ∀ x : Pos, Integrable (fun w : Phase => ‖rieszKernel α (w.1 - x)‖)
      (vlasovMeasure f s) ∧ ∫ w, ‖rieszKernel α (w.1 - x)‖ ∂(vlasovMeasure f s) ≤ Kr)
    (hKp0 : 0 ≤ Kp) (hKp : ∫ p : Phase × Phase, ‖rieszKernel α (p.1.1 - p.2.1)‖
      ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤ Kp)
    (hA0 : 0 ≤ A) (hKs : ∀ x : Pos, Integrable (fun w : Phase => ‖bkKs α δ (x - w.1)‖)
      (vlasovMeasure f s) ∧ ∫ w, ‖bkKs α δ (x - w.1)‖ ∂(vlasovMeasure f s) ≤ A * δ)
    (hBk0 : 0 ≤ Bk) (hKb : ∀ x : Pos, Integrable (fun w : Phase => ‖bkKb α δ (x - w.1)‖ ^ 2)
      (vlasovMeasure f s) ∧ ∫ w, ‖bkKb α δ (x - w.1)‖ ^ 2 ∂(vlasovMeasure f s) ≤ Bk * δ⁻¹) :
    BsData (vlasovMeasure f s) δ :=
  { g := fun x z => beG Q x z
    Kf := fun x z => rieszKernel α (x.1 - z.1)
    Ks := fun x z => bkKs α δ (x.1 - z.1)
    E := fun x => rieszField α f s x.1
    QT := fun x z => ∫ w, Q x w * linearisedKernel α f s w z ∂(vlasovMeasure f s)
    P0 := ∫ p : Phase × Phase, Q p.1 p.2 * linearisedKernel α f s p.1 p.2
      ∂((vlasovMeasure f s).prod (vlasovMeasure f s))
    Cg := C
    Cq := C * Bsc * (Kr + Kp + 2 * Ce)
    Ce := Ce
    A := A
    B := Bk
    hδ0 := hδ0
    hδ1 := hδ1
    hCg0 := hC
    hCq0 := mul_nonneg (mul_nonneg hC hBsc0) (by linarith)
    hA0 := hA0
    hB0 := hBk0
    hgB := fun x z => hQg x z
    hQTB := fun x z => be_QTB h hα hs hQb hC hBsc0 hB hCe0 hCe hKr0 hKp0 hKr x z
    hEB := fun x => hCe x.1
    hmeas_g := be_beG_measurable hQ
    hmeas_Kf := be_meas_Kf α
    hmeas_Ks := be_meas_Ks α δ
    hmeas_E := (pr_field_measurable h hs).comp measurable_fst
    hmeas_QT := be_meas_QT h hs hQ
    hg_cent := fun x => be_beG_cent h hs hQ hQb hQg hcent x
    hKf_row := fun x => be_K_row_int h hα hs x.1
    hKs_row := fun x => be_Ks_row h hα hα2 hδ0 hδ1 hs hKs x
    hKs_col := fun z => be_Ks_col hKs z
    hKs_prod := be_Ks_prod h hα hα2 hδ0 hδ1 hs
    hKb_row := fun x => be_Kb_row hKb x
    hKb_col := fun z => be_Kb_col hKb z
    hKb_prod := (be_prod_of_row (ν := vlasovMeasure f s)
      (G := fun x z : Phase => ‖bkKb α δ (x.1 - z.1)‖ ^ 2)
      (((be_measurable_bkKb α δ).comp ((measurable_fst.comp measurable_fst).sub
        (measurable_fst.comp measurable_snd))).norm.pow_const 2)
      (fun p => by positivity) (fun x => hKb x.1)).congr
        (Filter.Eventually.of_forall fun p => (be_Kb_sq_eq α δ p.1 p.2).symm)
    hKbv_prod := (be_K_prod_int h hα hs).sub (be_Ks_prod h hα hα2 hδ0 hδ1 hs)
    hE_def := fun x => (be_E_eq h hs x.1).symm
    hrow_s := fun x => (hKs x.1).2
    hcol_s := fun z => be_Ks_col_bound hKs z
    hrow_b := fun x => be_Kb_row_bound hδ0 hKb x
    hcol_b := fun z => be_Kb_col_bound hKb z
    hP0B := be_P0B h hα hs hQb hC hBsc0 hB hCe0 hCe hKr0 hKp0 hKp
    hQT_c1 := fun x => be_QT_c1 h hα hs hQ hQb x
    hQT_c2 := fun y => be_QT_c2 h hα hs hQ hQb hsymm hcent y
    hI1 := be_hI1 h hα hs hQ hQb hQg hcent
    hI2 := fun z z' => be_hI2 h hα hs hsymm hQ hQb hQg z z' }

/-- **The static error bound.** For a symmetric, `C¹`, bounded, centred `Q` with bounded velocity
gradient, the static Vlasov-Riesz error `beErr` is integrable under the product law and
`∫ |beErr| ≤ C' N^(-1/8)` uniformly in `s ∈ [0, T]`. -/
theorem be_static {α T : ℝ} {f : ℝ → Phase → ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hbase : BaseProfile α T f) (C : ℝ) (hC : 0 ≤ C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ s ∈ Set.Icc 0 T, ∀ Q : Phase → Phase → ℝ,
      (∀ z z' : Phase, Q z z' = Q z' z) →
      ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) →
      (∀ z z' : Phase, |Q z z'| ≤ C ∧ ‖beG Q z z'‖ ≤ C) →
      (∀ z : Phase, ∫ z', Q z z' ∂(vlasovMeasure f s) = 0) →
      ∀ N : ℕ, 2 ≤ N →
        Integrable (beErr α f s Q N) (RieszChaos.productLaw f s N) ∧
        ∫ Z, |beErr α f s Q N Z| ∂(RieszChaos.productLaw f s N) ≤ C' * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
  have hIR : IsRieszExponent α := ⟨hα1, by linarith⟩
  obtain ⟨Ce, hCe0, hCe⟩ := pr_field_bounded hbase.toC2
  obtain ⟨Bsc, hBsc0, hBsc⟩ := pr_score_bound hbase.toC2
  obtain ⟨Kr, hKr0, hKr⟩ := be_K_norm_bound hbase hIR
  obtain ⟨Kp, hKp0, hKp⟩ := be_K_prod_norm_bound hbase hIR
  obtain ⟨As, hAs0, hAs⟩ := be_Ks_row_real hbase hIR hα2
  obtain ⟨Bk, hBk0, hBk⟩ := be_Kb_row_real hbase hIR hα2
  have hCq0 : 0 ≤ C * Bsc * (Kr + Kp + 2 * Ce) :=
    mul_nonneg (mul_nonneg hC hBsc0) (by linarith)
  have h1 := Real.sqrt_nonneg (2 * C ^ 2 * (Bk + 4 * Ce ^ 2))
  have h2 := Real.sqrt_nonneg (96 * C ^ 2 * Bk)
  have h3 : 0 ≤ 12 * C * As := mul_nonneg (mul_nonneg (by norm_num) hC) hAs0
  have h4 : 0 ≤ 5 * (C * Bsc * (Kr + Kp + 2 * Ce)) := mul_nonneg (by norm_num) hCq0
  refine ⟨2 * √(2 * C ^ 2 * (Bk + 4 * Ce ^ 2)) + √(96 * C ^ 2 * Bk) + 12 * C * As
    + 5 * (C * Bsc * (Kr + Kp + 2 * Ce)), by linarith, ?_⟩
  intro s hs Q hsymm hQ hQb hcent N hN
  have hs' : s ∈ profileTimeInterval T := by
    unfold profileTimeInterval
    exact ⟨hs.1, by linarith [hs.2]⟩
  have hcb : ∀ z z' : Phase, |Q z z'| ≤ C := fun z z' => (hQb z z').1
  have hcg : ∀ z z' : Phase, ‖beG Q z z'‖ ≤ C := fun z z' => (hQb z z').2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hδ0 : (0 : ℝ) < (N : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos hN0 _
  have hδ1 : (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  haveI := be_prob_vlasov hbase hs'
  let S : BsData (vlasovMeasure f s) ((N : ℝ) ^ (-(3 / 4 : ℝ))) :=
    be_bsData hbase hIR hα2 hs' hδ0 hδ1 hsymm hQ hC hcb hcg hcent hCe0 (hCe s hs')
      hBsc0 (hBsc s hs') hKr0 (hKr s hs') hKp0 (hKp s hs') hAs0
      (fun x => hAs _ hδ0 hδ1 s hs' x) hBk0 (fun x => hBk _ hδ0 hδ1 s hs' x)
  have hL : RieszChaos.productLaw f s N = Measure.pi (fun _ : Fin N => vlasovMeasure f s) := rfl
  have hEq : beErr α f s Q N = bsErr S N := funext fun Z => (bs_err_spec S N Z).symm
  rw [hL, hEq]
  exact ⟨bs_err_integrable S N hN, bs_rate N hN S⟩

end RieszChaos.Proofs
