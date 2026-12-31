module

public import RieszChaos.ProofsB.Cut.CoulSymbolDefs
public import RieszChaos.ProofsB.Cut.MixJetShellCenter
public import RieszChaos.ProofsB.Cut.CoulMixtureRows
public import RieszChaos.ProofsB.Cut.MixSliceData
public import RieszChaos.ProofsB.Cut.MixSymbolReg
public import RieszChaos.ProofsB.Cut.MixJetShellField
public import RieszChaos.ProofsB.Cut.CoulShellSource
public import RieszChaos.ProofsB.Cut.CoulOuterRows
public import RieszChaos.ProofsB.Cut.DiscardSplit
public import RieszChaos.ProofsB.M3.KernelJets
public import RieszChaos.ProofsB.MshKernel
public import RieszChaos.ProofsB.ShlL2Kernel
public import RieszChaos.ProofsB.Cut.DiscardForceMoment

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter RieszChaos.Proofs
open scoped InnerProductSpace ENNReal

/-- The shell term of the centred symbol kernel. -/
noncomputable def tel_u (D : CutTrial) (r : ℝ) (N : ℕ) (s : ℝ) (z : Phase) : ℝ :=
  ⟪D.a N s z, shellRieszField D.α D.χ r (D.F N) s (position z)⟫_ℝ + cut_mix_G D r N s (position z)

/-- The two-point kernel `⟪a z - a w, K(x - y)⟫`. -/
noncomputable def tel_pair (a : Phase → Pos) (K : Pos → Pos) : Phase → Phase → ℝ :=
  fun z w => ⟪a z - a w, K (position z - position w)⟫_ℝ

/-- Slices of a two-point kernel and its double integral are integrable. -/
def tel_Slice (μ : Measure Phase) (Q : Phase → Phase → ℝ) : Prop :=
  (∀ z, Integrable (Q z) μ) ∧ (∀ w, Integrable (fun z => Q z w) μ) ∧
    Integrable (fun w => ∫ w', Q w w' ∂μ) μ

theorem tel_slice_add {μ : Measure Phase} {Q R : Phase → Phase → ℝ}
    (hQ : tel_Slice μ Q) (hR : tel_Slice μ R) :
    tel_Slice μ (fun z w => Q z w + R z w) ∧ ∀ z w,
      separatelyCentredKernel μ (fun z w => Q z w + R z w) z w =
        separatelyCentredKernel μ Q z w + separatelyCentredKernel μ R z w := by
  have hin (w : Phase) : ∫ w', (Q w w' + R w w') ∂μ = ∫ w', Q w w' ∂μ + ∫ w', R w w' ∂μ :=
    integral_add (hQ.1 w) (hR.1 w)
  refine ⟨⟨fun z => (hQ.1 z).add (hR.1 z), fun w => (hQ.2.1 w).add (hR.2.1 w), ?_⟩, fun z w => ?_⟩
  · simp only [hin]
    exact hQ.2.2.add hR.2.2
  · unfold separatelyCentredKernel
    dsimp only
    rw [integral_add (hQ.1 z) (hR.1 z), integral_add (hQ.2.1 w) (hR.2.1 w)]
    simp only [hin]
    rw [integral_add hQ.2.2 hR.2.2]
    ring

theorem tel_centred_fix {μ : Measure Phase} {Q : Phase → Phase → ℝ}
    (h : IsSeparatelyCentred μ Q) (z w : Phase) : separatelyCentredKernel μ Q z w = Q z w := by
  obtain ⟨h1, h2⟩ := h
  unfold separatelyCentredKernel
  simp [h1, h2]

theorem tel_one_var {μ : Measure Phase} [IsProbabilityMeasure μ] {v : Phase → ℝ}
    (hv : Integrable v μ) (c : ℝ) :
    tel_Slice μ (fun z w => v z + v w + c) ∧
      ∀ z w, separatelyCentredKernel μ (fun z w => v z + v w + c) z w = 0 := by
  have hin (w : Phase) : ∫ w', (v w + v w' + c) ∂μ = v w + ∫ w', v w' ∂μ + c := by
    have i1 : Integrable (fun w' => v w + v w') μ := (integrable_const (v w)).add hv
    have i2 : Integrable (fun _ : Phase => v w) μ := integrable_const _
    rw [integral_add i1 (integrable_const c), integral_add i2 hv]
    simp
  have hcol (w : Phase) : ∫ w', (v w' + v w + c) ∂μ = ∫ w', v w' ∂μ + v w + c := by
    have i1 : Integrable (fun w' => v w' + v w) μ := hv.add (integrable_const (v w))
    have i2 : Integrable (fun _ : Phase => v w) μ := integrable_const _
    rw [integral_add i1 (integrable_const c), integral_add hv i2]
    simp
  have hdbl : ∫ w, (∫ w', (v w + v w' + c) ∂μ) ∂μ =
      ∫ w', v w' ∂μ + ∫ w', v w' ∂μ + c := by
    simp only [hin]
    have i1 : Integrable (fun w => v w + ∫ w', v w' ∂μ) μ :=
      hv.add (integrable_const _)
    have i2 : Integrable (fun _ : Phase => ∫ w', v w' ∂μ) μ := integrable_const _
    rw [integral_add i1 (integrable_const c), integral_add hv i2]
    simp
  refine ⟨⟨fun z => ((integrable_const (v z)).add hv).add (integrable_const c),
    fun w => (hv.add (integrable_const (v w))).add (integrable_const c), ?_⟩, fun z w => ?_⟩
  · have e : (fun w => ∫ w', (v w + v w' + c) ∂μ) = fun w => v w + (∫ w', v w' ∂μ + c) :=
      funext fun w => by rw [hin w]; ring
    rw [e]
    exact hv.add (integrable_const _)
  · unfold separatelyCentredKernel
    dsimp only
    rw [hin z, hcol w, hdbl]
    ring

theorem tel_sum {μ : Measure Phase} [IsProbabilityMeasure μ] {Q : ℕ → Phase → Phase → ℝ}
    (hQ : ∀ k, tel_Slice μ (Q k)) (n : ℕ) :
    tel_Slice μ (fun z w => ∑ k ∈ Finset.range n, Q k z w) ∧
      ∀ z w, separatelyCentredKernel μ (fun z w => ∑ k ∈ Finset.range n, Q k z w) z w =
        ∑ k ∈ Finset.range n, separatelyCentredKernel μ (Q k) z w := by
  induction n with
  | zero =>
    refine ⟨⟨fun z => by simp, fun w => by simp, by simp⟩, fun z w => ?_⟩
    simp [separatelyCentredKernel]
  | succ n ih =>
    have e : (fun z w => ∑ k ∈ Finset.range (n+1), Q k z w) =
        fun z w => (∑ k ∈ Finset.range n, Q k z w) + Q n z w := by
      funext z w
      rw [Finset.sum_range_succ]
    obtain ⟨h1, h2⟩ := tel_slice_add ih.1 (hQ n)
    rw [e]
    refine ⟨h1, fun z w => ?_⟩
    rw [h2, ih.2, Finset.sum_range_succ]

theorem tel_slice_of_dom {μ : Measure Phase} [IsProbabilityMeasure μ] {P g : Phase → Phase → ℝ}
    (hPm : Measurable (fun p : Phase × Phase => P p.1 p.2))
    (hPg : ∀ z w, ‖P z w‖ ≤ g z w) (hgr : ∀ z, Integrable (g z) μ)
    (hgc : ∀ w, Integrable (fun z => g z w) μ) {C : ℝ} (hgi : ∀ w, ∫ w', g w w' ∂μ ≤ C) :
    tel_Slice μ P := by
  have hr (z : Phase) : Integrable (P z) μ :=
    (hgr z).mono' (hPm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun w => hPg z w)
  have hc (w : Phase) : Integrable (fun z => P z w) μ :=
    (hgc w).mono' (hPm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun z => hPg z w)
  refine ⟨hr, hc, ?_⟩
  have hb (w : Phase) : ‖∫ w', P w w' ∂μ‖ ≤ C :=
    (norm_integral_le_of_norm_le (hgr w) (ae_of_all _ fun w' => hPg w w')).trans (hgi w)
  exact (integrable_const C).mono'
    (hPm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.aestronglyMeasurable
    (ae_of_all _ hb)

theorem tel_rk_of_lintegral {μ : Measure Phase} {C : ℝ≥0∞} (hC : C < ⊤)
    (H : ∀ x : Pos, ∫⁻ w, ENNReal.ofReal ‖rieszKernel 2 (x - position w)‖ ∂μ ≤ C) :
    (∀ x : Pos, Integrable (fun w => ‖rieszKernel 2 (x - position w)‖) μ) ∧
      ∀ x : Pos, ∫ w, ‖rieszKernel 2 (x - position w)‖ ∂μ ≤ C.toReal := by
  have hm (x : Pos) : Measurable (fun w : Phase => ‖rieszKernel 2 (x - position w)‖) :=
    ((pr_rieszKernel_measurable 2).comp (measurable_const.sub measurable_fst)).norm
  have hI (x : Pos) : Integrable (fun w => ‖rieszKernel 2 (x - position w)‖) μ :=
    ⟨(hm x).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w => norm_nonneg _)).2 ((H x).trans_lt hC)⟩
  refine ⟨hI, fun x => ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => norm_nonneg _)
    (hm x).aestronglyMeasurable]
  exact ENNReal.toReal_mono (ne_top_of_lt hC) (H x)

theorem tel_good_slice {μ : Measure Phase} [IsProbabilityMeasure μ] {K : Pos → Pos}
    {a : Phase → Pos} {L : ℝ} (ha : Measurable a) (hL : ∀ z, ‖a z‖ ≤ L)
    (hK : Measurable K) (hKb : ∀ y, ‖K y‖ ≤ ‖rieszKernel 2 y‖)
    (hrk : ∀ x : Pos, Integrable (fun w => ‖rieszKernel 2 (x - position w)‖) μ)
    {C : ℝ} (hC : ∀ x : Pos, ∫ w, ‖rieszKernel 2 (x - position w)‖ ∂μ ≤ C) :
    tel_Slice μ (tel_pair a K) := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hL2 : 0 ≤ 2 * L := mul_nonneg (by norm_num) hL0
  have hab (z w : Phase) : ‖a z - a w‖ ≤ 2 * L :=
    (norm_sub_le _ _).trans (by linarith [hL z, hL w])
  have hcol (y : Pos) : Integrable (fun z => ‖rieszKernel 2 (position z - y)‖) μ := by
    have e : (fun z => ‖rieszKernel 2 (position z - y)‖) =
        fun z => ‖rieszKernel 2 (y - position z)‖ :=
      funext fun z => by rw [show position z - y = -(y - position z) from (neg_sub _ _).symm,
        rieszKernel_neg, norm_neg]
    rw [e]
    exact hrk y
  have hPm : Measurable (fun p : Phase × Phase => tel_pair a K p.1 p.2) :=
    ((ha.comp measurable_fst).sub (ha.comp measurable_snd)).inner
      (hK.comp ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))
  refine tel_slice_of_dom (g := fun z w => (2 * L) * ‖rieszKernel 2 (position z - position w)‖)
    hPm (fun z w => ?_) (fun z => (hrk (position z)).const_mul (2 * L))
    (fun w => (hcol (position w)).const_mul (2 * L)) (C := 2 * L * C) (fun w => ?_)
  · unfold tel_pair
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hab z w) (hKb _) (norm_nonneg _) hL2)
  · show ∫ w', (2 * L) * ‖rieszKernel 2 (position w - position w')‖ ∂μ ≤ 2 * L * C
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hC (position w)) hL2

theorem tel_shell_le {α : ℝ} (hα : α = 2) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (r : ℝ)
    (y : Pos) : ‖shellRieszKernel α χ r y‖ ≤ ‖rieszKernel 2 y‖ := by
  subst hα
  unfold shellRieszKernel
  split_ifs with hr
  · rw [norm_smul]
    have h0 : 0 ≤ ‖y‖ / r := by positivity
    have h1 : 0 ≤ 2 * ‖y‖ / r := by positivity
    have h2 : ‖χ (‖y‖ / r) - χ (2 * ‖y‖ / r)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hχ.le_one h0, hχ.le_one h1, hχ.nonneg h0, hχ.nonneg h1]
    exact mul_le_of_le_one_left (norm_nonneg _) h2
  · simp

theorem tel_disc_le {α : ℝ} (hα : α = 2) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ}
    (hR : 0 < R) (y : Pos) : ‖cut_discard_force α χ R y‖ ≤ ‖rieszKernel 2 y‖ := by
  subst hα
  unfold cut_discard_force
  rw [norm_smul]
  have h0 : 0 ≤ ‖y‖ / R := by positivity
  have h2 : ‖χ (‖y‖ / R)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hχ.le_one h0, hχ.nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) h2

theorem tel_reg_le {α : ℝ} (hα : α = 2) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ}
    (hR : 0 < R) (y : Pos) : ‖regularisedKernel α χ R y‖ ≤ ‖rieszKernel 2 y‖ := by
  subst hα
  exact cut_coul_reg_le χ hχ hR y

theorem tel_decomp {α : ℝ} {χ : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (n : ℕ)
    (hn : 0 < R / (2:ℝ)^n) (y : Pos) :
    rieszKernel α y = (∑ k ∈ Finset.range n, shellRieszKernel α χ (R/(2:ℝ)^k) y) +
      cut_discard_force α χ (R/(2:ℝ)^n) y + regularisedKernel α χ R y := by
  have hT (m : ℕ) : ∑ k ∈ Finset.range m, shellRieszKernel α χ (R/(2:ℝ)^k) y =
      regularisedKernel α χ (R/(2:ℝ)^m) y - regularisedKernel α χ R y := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, msh_shellRieszKernel_eq_sub,
        show R/(2:ℝ)^m/2 = R/(2:ℝ)^(m+1) by rw [pow_succ, div_div]]
      abel
  rw [hT n]
  unfold cut_discard_force regularisedKernel
  rw [if_pos hn, if_pos hR]
  simp only [sub_smul, one_smul]
  abel

theorem tel_shell_identity (D : CutTrial) (r : ℝ) (N : ℕ) (s : ℝ) (z w : Phase) :
    tel_pair (D.a N s) (shellRieszKernel D.α D.χ r) z w =
      cut_mix_q D r N s z w + ((⟪D.a N s z, shellRieszField D.α D.χ r (D.F N) s (position z)⟫_ℝ +
          cut_mix_G D r N s (position z)) +
        (⟪D.a N s w, shellRieszField D.α D.χ r (D.F N) s (position w)⟫_ℝ +
          cut_mix_G D r N s (position w)) + -(2 * cut_mix_c D r N s)) := by
  have hodd (x y : Pos) : shellRieszKernel D.α D.χ r (y - x) =
      -shellRieszKernel D.α D.χ r (x - y) := by
    rw [← neg_sub x y, shl_shellRieszKernel_neg]
  unfold tel_pair cut_mix_q cut_mix_lin
  rw [hodd (position z) (position w)]
  simp only [inner_sub_left, inner_sub_right, inner_neg_right]
  ring

theorem tel_shell_sep {μ : Measure Phase} [IsProbabilityMeasure μ] {P q : Phase → Phase → ℝ}
    {u : Phase → ℝ} {c' : ℝ} (hP : tel_Slice μ P) (hu : Integrable u μ)
    (hid : ∀ z w, P z w = q z w + (u z + u w + c')) (hq : IsSeparatelyCentred μ q)
    (z w : Phase) : separatelyCentredKernel μ P z w = q z w := by
  have hqS : tel_Slice μ q := by
    have e : q = fun z w => P z w + (-u z + -u w + -c') :=
      funext fun z => funext fun w => by rw [hid z w]; ring
    rw [e]
    exact (tel_slice_add hP (tel_one_var hu.neg (-c')).1).1
  have hPq : separatelyCentredKernel μ P =
      separatelyCentredKernel μ (fun z w => q z w + (u z + u w + c')) :=
    congrArg (separatelyCentredKernel μ) (funext fun z => funext fun w => hid z w)
  have hsum := (tel_slice_add hqS (tel_one_var hu c').1).2 z w
  rw [hPq]
  rw [hsum, tel_centred_fix hq, (tel_one_var hu c').2 z w, add_zero]

theorem tel_small (D : CutTrial) (N : ℕ) (s : ℝ) :
    cut_small D N s = separatelyCentredKernel (vlasovMeasure (D.F N) s)
      (tel_pair (D.a N s) (cut_discard_force D.α D.χ (signRstar D.row N))) := by
  unfold cut_small
  congr 1
  funext z w
  simp only [tel_pair, symbolKernel, cut_discard_force, real_inner_smul_right]

theorem tel_u_integrable (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ}
    (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Icc 0 D.T) [IsProbabilityMeasure (vlasovMeasure (D.F N) s)]
    {r : ℝ} (hr : 0 < r)
    (ha : Continuous (D.a N s)) {L : ℝ} (hL : ∀ z, ‖D.a N s z‖ ≤ L)
    (hrk : ∀ x : Pos, Integrable (fun w => ‖rieszKernel 2 (x - position w)‖)
      (vlasovMeasure (D.F N) s))
    {C0 : ℝ} (hC0 : ∀ x : Pos, ∫ w, ‖rieszKernel 2 (x - position w)‖
      ∂vlasovMeasure (D.F N) s ≤ C0)
    (hKb : ∀ y, ‖shellRieszKernel D.α D.χ r y‖ ≤ ‖rieszKernel 2 y‖) :
    Integrable (tel_u D r N s) (vlasovMeasure (D.F N) s) := by
  have hs' : s ∈ profileTimeInterval D.T := profileTimeInterval_subset hs
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  obtain ⟨Cf, hCf, HE⟩ := cut_mix_shell_field_jets D hm
  have hEc : Continuous (shellRieszField D.α D.χ r (D.F N) s) :=
    (HE N hN r hr s hs').1.continuous
  have hEb (x : Pos) : ‖shellRieszField D.α D.χ r (D.F N) s x‖ ≤ Cf * r ^ (3 - D.α) := by
    have h := (HE N hN r hr s hs').2 0 (by norm_num) x
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] using h
  have hGc : Continuous (cut_mix_G D r N s) :=
    cut_mix_G_continuous D hN hs' hr ha hL
  have hGb (x : Pos) : ‖cut_mix_G D r N s x‖ ≤ L * C0 := by
    unfold cut_mix_G
    refine (norm_integral_le_of_norm_le ((hrk x).const_mul L) (ae_of_all _ fun w => ?_)).trans ?_
    · calc ‖⟪D.a N s w, shellRieszKernel D.α D.χ r (position w - x)⟫_ℝ‖
            ≤ ‖D.a N s w‖ * ‖shellRieszKernel D.α D.χ r (position w - x)‖ :=
              norm_inner_le_norm _ _
        _ ≤ L * ‖rieszKernel 2 (position w - x)‖ :=
              mul_le_mul (hL w) (hKb _) (norm_nonneg _) hL0
        _ = L * ‖rieszKernel 2 (x - position w)‖ := by
              rw [show position w - x = -(x - position w) from (neg_sub _ _).symm,
                rieszKernel_neg, norm_neg]
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hC0 x) hL0
  have hcont : Continuous (tel_u D r N s) := by
    unfold tel_u
    exact (ha.inner (hEc.comp continuous_fst)).add (hGc.comp continuous_fst)
  refine Integrable.of_bound hcont.aestronglyMeasurable (L * (Cf * r ^ (3 - D.α)) + L * C0)
    (ae_of_all _ fun z => ?_)
  unfold tel_u
  refine (norm_add_le _ _).trans (add_le_add ?_ (hGb _))
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (hL z) (hEb _) (norm_nonneg _) hL0)

/-- The Coulomb kernel is the sum of the shells, the small part and the outer part. -/
theorem cut_coul_symbol_telescope (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (ha : cut_mix_symbol D)
    (hα : D.α = 2) (hr : D.row = scalesRowCoulomb) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) (z w : Phase) :
    cut_coul_mix_bare D N s z w =
      cut_coul_mix_shell_kernel D N s z w + cut_small D N s z w +
        cut_coul_mixture_outer D N s z w := by
  have hs' : s ∈ profileTimeInterval D.T := profileTimeInterval_subset hs
  have : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs'
  obtain ⟨CE, E0, hCt, -, H⟩ := cut_coul_mixture_pair_rows D hm
  obtain ⟨hrk, hC0⟩ := tel_rk_of_lintegral hCt (fun x => (H N hN s hs x).1)
  obtain ⟨L, hL0, hL⟩ := cut_mix_symbol_bounded D hm ha hN hs
  have hcont : Continuous (D.a N s) := by
    have hh := (cut_triple_symbol_continuous D N hN).comp
      ((continuous_const : Continuous (fun _ : Phase => s)).prodMk continuous_id)
    change Continuous (D.a N (flowClamp D.T s)) at hh
    rwa [flowClamp_eq_of_mem hs'] at hh
  have hmeas : Measurable (D.a N s) := hcont.measurable
  have hR : 0 < cut_coul_shell_top_at N := (cut_coul_shell_outer_scale hN).1
  have hpos (k : ℕ) : 0 < cut_coul_shell_top_at N / (2:ℝ)^k := div_pos hR (by positivity)
  have hRs : cut_coul_shell_top_at N / (2:ℝ)^cut_coul_shell_count_at N =
      signRstar scalesRowCoulomb N := cut_coul_shell_anchor N
  have hRs_pos : 0 < signRstar scalesRowCoulomb N := signRstar_pos scalesRowCoulomb hN
  have hshell (k : ℕ) : tel_Slice (vlasovMeasure (D.F N) s)
      (tel_pair (D.a N s) (shellRieszKernel D.α D.χ (cut_coul_shell_top_at N / (2:ℝ)^k))) :=
    tel_good_slice hmeas hL (mthree_kernel_smooth (α := D.α) D.hχ (hpos k)).continuous.measurable
      (fun y => tel_shell_le hα D.hχ _ y) hrk hC0
  have hdisc : tel_Slice (vlasovMeasure (D.F N) s)
      (tel_pair (D.a N s) (cut_discard_force D.α D.χ (signRstar scalesRowCoulomb N))) :=
    tel_good_slice hmeas hL (cut_discard_force_meas D.hχ D.α hRs_pos)
      (tel_disc_le hα D.hχ hRs_pos) hrk hC0
  have hreg : tel_Slice (vlasovMeasure (D.F N) s)
      (tel_pair (D.a N s) (regularisedKernel D.α D.χ (cut_coul_shell_top_at N))) :=
    tel_good_slice hmeas hL (pr_regKernel_measurable (α := D.α) D.hχ hR)
      (tel_reg_le hα D.hχ hR) hrk hC0
  have hdec (y : Pos) : rieszKernel D.α y =
      (∑ k ∈ Finset.range (cut_coul_shell_count_at N),
        shellRieszKernel D.α D.χ (cut_coul_shell_top_at N / (2:ℝ)^k) y) +
      cut_discard_force D.α D.χ (signRstar scalesRowCoulomb N) y +
      regularisedKernel D.α D.χ (cut_coul_shell_top_at N) y := by
    have h := tel_decomp (α := D.α) (χ := D.χ) hR (cut_coul_shell_count_at N)
      (by rw [hRs]; exact hRs_pos) y
    rw [hRs] at h
    exact h
  have hbare : cut_coul_mix_bare D N s = separatelyCentredKernel (vlasovMeasure (D.F N) s)
      (tel_pair (D.a N s) (rieszKernel D.α)) := by
    unfold cut_coul_mix_bare cut_coul_part tel_pair
    rw [hα]
  have houter : cut_coul_mixture_outer D N s = separatelyCentredKernel
      (vlasovMeasure (D.F N) s)
      (tel_pair (D.a N s) (regularisedKernel D.α D.χ (cut_coul_shell_top_at N))) := by
    unfold cut_coul_mixture_outer cut_coul_part tel_pair
    rw [hα]
  have hsmall := tel_small D N s
  rw [hr] at hsmall
  have hfull : tel_pair (D.a N s) (rieszKernel D.α) = fun z w =>
      ∑ k ∈ Finset.range (cut_coul_shell_count_at N),
        tel_pair (D.a N s) (shellRieszKernel D.α D.χ (cut_coul_shell_top_at N / (2:ℝ)^k)) z w +
      tel_pair (D.a N s) (cut_discard_force D.α D.χ (signRstar scalesRowCoulomb N)) z w +
      tel_pair (D.a N s) (regularisedKernel D.α D.χ (cut_coul_shell_top_at N)) z w := by
    funext z w
    simp only [tel_pair, hdec, inner_add_right, inner_sum]
  have hsum := tel_sum (μ := vlasovMeasure (D.F N) s)
    (Q := fun k =>
      tel_pair (D.a N s) (shellRieszKernel D.α D.χ (cut_coul_shell_top_at N / (2:ℝ)^k)))
    hshell (cut_coul_shell_count_at N)
  have h1 := tel_slice_add hsum.1 hdisc
  have h2 := tel_slice_add h1.1 hreg
  have hLfull : separatelyCentredKernel (vlasovMeasure (D.F N) s)
      (tel_pair (D.a N s) (rieszKernel D.α)) z w =
      (∑ k ∈ Finset.range (cut_coul_shell_count_at N), separatelyCentredKernel
        (vlasovMeasure (D.F N) s)
        (tel_pair (D.a N s) (shellRieszKernel D.α D.χ (cut_coul_shell_top_at N / (2:ℝ)^k))) z w) +
      separatelyCentredKernel (vlasovMeasure (D.F N) s)
        (tel_pair (D.a N s) (cut_discard_force D.α D.χ (signRstar scalesRowCoulomb N))) z w +
      separatelyCentredKernel (vlasovMeasure (D.F N) s)
        (tel_pair (D.a N s) (regularisedKernel D.α D.χ (cut_coul_shell_top_at N))) z w := by
    rw [hfull, h2.2 z w, h1.2 z w, hsum.2 z w]
  have hk (k : ℕ) (z w : Phase) : separatelyCentredKernel (vlasovMeasure (D.F N) s)
      (tel_pair (D.a N s) (shellRieszKernel D.α D.χ (cut_coul_shell_top_at N / (2:ℝ)^k))) z w =
      cut_mix_q D (cut_coul_shell_top_at N / (2:ℝ)^k) N s z w :=
    tel_shell_sep (u := tel_u D (cut_coul_shell_top_at N / (2:ℝ)^k) N s)
      (c' := -(2 * cut_mix_c D (cut_coul_shell_top_at N / (2:ℝ)^k) N s)) (hshell k)
      (tel_u_integrable D hm hN hs (r := cut_coul_shell_top_at N / (2:ℝ)^k) (hpos k) hcont hL
        hrk hC0 (fun y => tel_shell_le hα D.hχ _ y))
      (fun z w => tel_shell_identity D _ N s z w)
      (cut_mix_shell_center D hm hN hs' (hpos k) hcont hL) z w
  have hsumeq : ∑ k ∈ Finset.range (cut_coul_shell_count_at N), separatelyCentredKernel
      (vlasovMeasure (D.F N) s)
      (tel_pair (D.a N s) (shellRieszKernel D.α D.χ (cut_coul_shell_top_at N / (2:ℝ)^k))) z w =
      ∑ k ∈ Finset.range (cut_coul_shell_count_at N),
        cut_mix_q D (cut_coul_shell_top_at N / (2:ℝ)^k) N s z w :=
    Finset.sum_congr rfl fun k _ => hk k z w
  rw [hbare, hLfull, hsumeq, hsmall, houter]
  rfl

end RieszChaos.ProofsB
