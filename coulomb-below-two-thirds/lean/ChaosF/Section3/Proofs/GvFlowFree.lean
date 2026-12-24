module

public import ChaosF.Section3.Proofs.GvNearFree
public import ChaosF.Section3.Proofs.MeetProb

/-! # Part F, Section 3: the reference flow is near-free (JOB 1, `gn_flow`)

For two paths of the same Vlasov flow, the position and velocity differences are controlled by Gronwall
(in both time directions) and by the second-order Taylor expansion of the position difference.
Consequently the flow map `z ↦ φ (t₀ + u') (t₀ + u) z` is near-free with time `u' - u`. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

/-- The pair difference `(x.2, G x.1) - (y.2, G y.1)` is at most `K ‖x - y‖` when `G` is `K`-Lipschitz (`1 ≤ K`). -/
lemma gf_pair (K : ℝ) (hK : 1 ≤ K) (G : Pos → Pos) (hG : ∀ x y : Pos, ‖G x - G y‖ ≤ K * ‖x - y‖)
    (x y : Phase) : ‖((x.2, G x.1) : Phase) - ((y.2, G y.1) : Phase)‖ ≤ K * ‖x - y‖ := by
  have h1 : ‖x.2 - y.2‖ ≤ ‖x - y‖ := by
    have := norm_snd_le (x - y)
    rwa [Prod.snd_sub] at this
  have h2 : ‖G x.1 - G y.1‖ ≤ K * ‖x - y‖ := by
    have h := hG x.1 y.1
    have hf : ‖x.1 - y.1‖ ≤ ‖x - y‖ := by
      have := norm_fst_le (x - y)
      rwa [Prod.fst_sub] at this
    exact h.trans (mul_le_mul_of_nonneg_left hf (by linarith))
  rw [Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub]
  exact max_le (h1.trans (le_mul_of_one_le_left (norm_nonneg _) hK)) h2

/-- Forward Gronwall for the difference of two solutions, bounded at the left endpoint `w` of `Icc w hi`. -/
lemma gf_gron_fwd (K w hi δ0 : ℝ) (hK : 1 ≤ K) (a b : ℝ → Phase) (F : ℝ → Pos → Pos) (hw : w ≤ hi)
    (ha : ∀ v ∈ Icc w hi, HasDerivAt a ((a v).2, F v (a v).1) v)
    (hb : ∀ v ∈ Icc w hi, HasDerivAt b ((b v).2, F v (b v).1) v)
    (hF : ∀ v ∈ Icc w hi, ∀ x y : Pos, ‖F v x - F v y‖ ≤ K * ‖x - y‖)
    (h0 : ‖a w - b w‖ ≤ δ0) :
    ∀ v ∈ Icc w hi, ‖a v - b v‖ ≤ δ0 * Real.exp (K * (hi - w)) := by
  have e : w + (hi - w) = hi := by ring
  have key := sp_gron K (hi - w) δ0 w a b F (by linarith)
    (by rw [e]; exact ha) (by rw [e]; exact hb) (by rw [e]; exact hF) h0
  rw [max_eq_right hK, e] at key
  exact key

/-- Backward Gronwall: the difference of two solutions, bounded at the right endpoint `w` of `Icc lo w`. -/
lemma gf_gron_bwd (K lo w δ0 : ℝ) (hK : 1 ≤ K) (a b : ℝ → Phase) (F : ℝ → Pos → Pos) (hlo : lo ≤ w)
    (ha : ∀ v ∈ Icc lo w, HasDerivAt a ((a v).2, F v (a v).1) v)
    (hb : ∀ v ∈ Icc lo w, HasDerivAt b ((b v).2, F v (b v).1) v)
    (hF : ∀ v ∈ Icc lo w, ∀ x y : Pos, ‖F v x - F v y‖ ≤ K * ‖x - y‖)
    (h0 : ‖a w - b w‖ ≤ δ0) :
    ∀ v ∈ Icc lo w, ‖a v - b v‖ ≤ δ0 * Real.exp (K * (w - lo)) := by
  -- reversed difference `g x = a (w - x) - b (w - x)` for `x ∈ [0, w - lo]`
  set g : ℝ → Phase := fun x => a (w - x) - b (w - x) with hgdef
  set f' : ℝ → Phase := fun x => (-1 : ℝ) • ((a (w - x)).2, F (w - x) (a (w - x)).1) -
    (-1 : ℝ) • ((b (w - x)).2, F (w - x) (b (w - x)).1) with hf'def
  have hg : ∀ x ∈ Icc (0 : ℝ) (w - lo), HasDerivAt g (f' x) x := by
    intro x hx
    have hmem : w - x ∈ Icc lo w := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h2 : HasDerivAt (fun x : ℝ => w - x) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub w
    have hA : HasDerivAt (fun x => a (w - x))
        ((-1 : ℝ) • ((a (w - x)).2, F (w - x) (a (w - x)).1)) x := (ha (w - x) hmem).scomp x h2
    have hB : HasDerivAt (fun x => b (w - x))
        ((-1 : ℝ) • ((b (w - x)).2, F (w - x) (b (w - x)).1)) x := (hb (w - x) hmem).scomp x h2
    exact hA.sub hB
  have hbound : ∀ x ∈ Icc (0 : ℝ) (w - lo), ‖f' x‖ ≤ K * ‖g x‖ := by
    intro x hx
    have hmem : w - x ∈ Icc lo w := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hn : ‖f' x‖ = ‖((a (w - x)).2, F (w - x) (a (w - x)).1) -
        ((b (w - x)).2, F (w - x) (b (w - x)).1)‖ := by
      simp only [hf'def]
      rw [← smul_sub, norm_smul]
      simp
    rw [hn]
    exact gf_pair K hK (F (w - x)) (fun p q => hF (w - x) hmem p q) (a (w - x)) (b (w - x))
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := g) (f' := f') (δ := δ0) (K := K)
    (ε := 0) (a := 0) (b := w - lo)
    (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (by simpa [hgdef] using h0)
    (fun x hx => by rw [add_zero]; exact hbound x (Ico_subset_Icc_self hx))
  intro v hv
  have hx : w - v ∈ Icc (0 : ℝ) (w - lo) := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hk := key (w - v) hx
  simp only [hgdef, sub_sub_cancel] at hk
  rw [gronwallBound_ε0, sub_zero] at hk
  exact hk.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hv.1]) (by linarith)))
    (le_trans (norm_nonneg _) h0))

/-- Gronwall on an interval `Icc lo hi` containing the base point `w`, with the difference bounded at `w`. -/
lemma gf_gron_all (K lo hi w δ0 : ℝ) (hK : 1 ≤ K) (hδ0 : 0 ≤ δ0) (a b : ℝ → Phase) (F : ℝ → Pos → Pos)
    (hw : w ∈ Icc lo hi)
    (ha : ∀ v ∈ Icc lo hi, HasDerivAt a ((a v).2, F v (a v).1) v)
    (hb : ∀ v ∈ Icc lo hi, HasDerivAt b ((b v).2, F v (b v).1) v)
    (hF : ∀ v ∈ Icc lo hi, ∀ x y : Pos, ‖F v x - F v y‖ ≤ K * ‖x - y‖)
    (h0 : ‖a w - b w‖ ≤ δ0) :
    ∀ v ∈ Icc lo hi, ‖a v - b v‖ ≤ δ0 * Real.exp (K * (hi - lo)) := by
  intro v hv
  have hexp : Real.exp (K * (hi - lo)) ≥ Real.exp (K * (w - lo)) ∧ Real.exp (K * (hi - w)) ≤ Real.exp (K * (hi - lo)) := by
    constructor
    · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hw.2]) (by linarith))
    · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hw.1]) (by linarith))
  rcases le_total v w with h | h
  · have := gf_gron_bwd K lo w δ0 hK a b F hw.1
      (fun x hx => ha x ⟨hx.1, hx.2.trans hw.2⟩) (fun x hx => hb x ⟨hx.1, hx.2.trans hw.2⟩)
      (fun x hx => hF x ⟨hx.1, hx.2.trans hw.2⟩) h0 v ⟨hv.1, h⟩
    exact this.trans (mul_le_mul_of_nonneg_left hexp.1 hδ0)
  · have := gf_gron_fwd K w hi δ0 hK a b F hw.2
      (fun x hx => ha x ⟨hw.1.trans hx.1, hx.2⟩) (fun x hx => hb x ⟨hw.1.trans hx.1, hx.2⟩)
      (fun x hx => hF x ⟨hw.1.trans hx.1, hx.2⟩) h0 v ⟨h, hv.2⟩
    exact this.trans (mul_le_mul_of_nonneg_left hexp.2 hδ0)

/-- The drift of a difference of two solutions: the velocity difference is `K M |v - w|`-close to its value at `w`,
and the position difference is `K M (hi - lo) |v - w|`-close to the free drift. -/
lemma gf_drift (K lo hi w M : ℝ) (hK : 1 ≤ K) (a b : ℝ → Phase) (F : ℝ → Pos → Pos)
    (hw : w ∈ Icc lo hi)
    (ha : ∀ v ∈ Icc lo hi, HasDerivAt a ((a v).2, F v (a v).1) v)
    (hb : ∀ v ∈ Icc lo hi, HasDerivAt b ((b v).2, F v (b v).1) v)
    (hF : ∀ v ∈ Icc lo hi, ∀ x y : Pos, ‖F v x - F v y‖ ≤ K * ‖x - y‖)
    (hM : ∀ v ∈ Icc lo hi, ‖a v - b v‖ ≤ M) (v : ℝ) (hv : v ∈ Icc lo hi) :
    ‖(a v - b v).2 - (a w - b w).2‖ ≤ K * M * |v - w| ∧
    ‖(a v - b v).1 - (a w - b w).1 - (v - w) • (a w - b w).2‖ ≤ K * M * (hi - lo) * |v - w| := by
  have hK0 : 0 ≤ K := by linarith
  have hD : ∀ x ∈ Icc lo hi, HasDerivAt (fun x => a x - b x)
      (((a x).2, F x (a x).1) - ((b x).2, F x (b x).1)) x :=
    fun x hx => (ha x hx).sub (hb x hx)
  have hsnd : ∀ x ∈ Icc lo hi, HasDerivWithinAt (fun x => (a x - b x).2)
      ((F x (a x).1 - F x (b x).1)) (Icc lo hi) x := by
    intro x hx
    exact ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x (hD x hx)).hasDerivWithinAt
  have hbd : ∀ x ∈ Icc lo hi, ‖F x (a x).1 - F x (b x).1‖ ≤ K * M := by
    intro x hx
    have h2 : ‖(a x).1 - (b x).1‖ ≤ M := by
      have h3 : ‖(a x - b x).1‖ ≤ ‖a x - b x‖ := norm_fst_le _
      rw [Prod.fst_sub] at h3
      exact h3.trans (hM x hx)
    exact (hF x hx _ _).trans (mul_le_mul_of_nonneg_left h2 hK0)
  have hsd : ∀ x ∈ Icc lo hi, ‖(a x - b x).2 - (a w - b w).2‖ ≤ K * M * |x - w| := by
    intro x hx
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x => (a x - b x).2) (f' := fun x => F x (a x).1 - F x (b x).1)
      (s := Icc lo hi) (x := w) (y := x) (C := K * M) hsnd hbd (convex_Icc lo hi) hw hx
    simpa [Real.norm_eq_abs] using this
  have hsd' : ∀ x ∈ Icc lo hi, |x - w| ≤ hi - lo := fun x hx =>
    abs_le.2 ⟨by linarith [hx.1, hw.2], by linarith [hx.2, hw.1]⟩
  constructor
  · exact hsd v hv
  · have hg : ∀ x ∈ Icc lo hi, HasDerivWithinAt (fun x => (a x - b x).1 - (x - w) • (a w - b w).2)
        ((a x - b x).2 - (a w - b w).2) (Icc lo hi) x := by
      intro x hx
      have h1 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x (hD x hx)
      have h2 : HasDerivAt (fun x : ℝ => (x - w) • (a w - b w).2) ((1 : ℝ) • (a w - b w).2) x :=
        ((hasDerivAt_id x).sub_const w).smul_const _
      have h3 := h1.sub h2
      have hval : (ContinuousLinearMap.fst ℝ Pos Pos) (((a x).2, F x (a x).1) - ((b x).2, F x (b x).1))
          - (1 : ℝ) • (a w - b w).2 = (a x - b x).2 - (a w - b w).2 := by
        simp
      rw [hval] at h3
      exact h3.hasDerivWithinAt
    have hbd2 : ∀ x ∈ Icc lo hi, ‖(a x - b x).2 - (a w - b w).2‖ ≤ K * M * (hi - lo) := by
      intro x hx
      exact (hsd x hx).trans (mul_le_mul_of_nonneg_left (hsd' x hx)
        (mul_nonneg hK0 ((norm_nonneg _).trans (hM w hw))))
    have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hbd2 (convex_Icc lo hi) hw hv
    have e : (a v - b v).1 - (a w - b w).1 - (v - w) • (a w - b w).2
        = (fun x => (a x - b x).1 - (x - w) • (a w - b w).2) v -
          (fun x => (a x - b x).1 - (x - w) • (a w - b w).2) w := by
      simp only [sub_self, zero_smul, sub_zero]
      abel
    have hn : ‖v - w‖ = |v - w| := Real.norm_eq_abs _
    rw [e, ← hn]
    exact key

/-- **Job 1, `gn_flow`.** For a `ChaosData` datum and a reference flow, the flow map between two times `t₀ + u`, `t₀ + u'`
of the window `[0, 3H]` is near-free with time `u' - u` and constant `36 max(1, Cf)`, for all `0 < H ≤ H₀`. -/
theorem gn_flow (T pad Cf cf : ℝ) (hpad : 0 < pad) :
    ∃ C H₀ : ℝ, 0 < C ∧ 0 < H₀ ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ H : ℝ, 0 < H → H ≤ H₀ → ∀ t₀ ∈ Icc 0 T, ∀ u ∈ Icc 0 (3 * H), ∀ u' ∈ Icc 0 (3 * H),
        NearFree H (u' - u) C (fun z => φ (t₀ + u') (t₀ + u) z) := by
  have hK1 : (1 : ℝ) ≤ max 1 Cf := le_max_left _ _
  have hKpos : (0 : ℝ) < 126 * max 1 Cf := by linarith
  refine ⟨36 * max 1 Cf, min (1 / (126 * max 1 Cf)) (pad / 4), by linarith,
    lt_min (div_pos one_pos hKpos) (by linarith), ?_⟩
  intro f hf φ hφ H hH hHle t₀ ht₀ u hu u' hu'
  set K := max 1 Cf with hKdef
  have hK0 : 0 ≤ K := by linarith
  have hHK : K * H ≤ 1 / 126 := by
    have h1 : H ≤ 1 / (126 * K) := hHle.trans (min_le_left _ _)
    have h2 : H * (126 * K) ≤ 1 := (le_div_iff₀ hKpos).1 h1
    have e : H * (126 * K) = 126 * (K * H) := by ring
    linarith
  have hHp : H ≤ pad / 4 := hHle.trans (min_le_right _ _)
  have hH3 : 3 * H < pad := by linarith
  have hwin : ∀ v ∈ Icc (t₀ - 3 * H) (t₀ + 3 * H), v ∈ paddedWindow T pad := by
    intro v hv
    simp only [paddedWindow, mem_Ioo]
    constructor
    · linarith [hv.1, ht₀.1]
    · linarith [hv.2, ht₀.2]
  have hu_J : t₀ + u ∈ Icc (t₀ - 3 * H) (t₀ + 3 * H) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hu'_J : t₀ + u' ∈ Icc (t₀ - 3 * H) (t₀ + 3 * H) := ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
  have hw_win : t₀ + u ∈ paddedWindow T pad := hwin _ hu_J
  have hJ : Icc (t₀ - 3 * H) (t₀ + 3 * H) = Icc (t₀ - 3 * H) (t₀ + 3 * H) := rfl
  have hexp_bd : Real.exp (K * ((t₀ + 3 * H) - (t₀ - 3 * H))) ≤ 21 / 20 := by
    apply sp_exp_small
    · have : (0 : ℝ) ≤ H := hH.le
      nlinarith
    · have e6 : K * ((t₀ + 3 * H) - (t₀ - 3 * H)) = 6 * (K * H) := by ring
      rw [e6]
      linarith
  have hself : ∀ y : Phase, φ (t₀ + u) (t₀ + u) y = y := fun y => hφ.self _ hw_win y
  have hF : ∀ v ∈ Icc (t₀ - 3 * H) (t₀ + 3 * H), ∀ x y : Pos,
      ‖RepulsiveChaos.E f v x - RepulsiveChaos.E f v y‖ ≤ K * ‖x - y‖ := fun v hv x y =>
    (sp_E_lip T pad Cf cf f hf v (hwin v hv) x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  intro z z'
  have ha : ∀ v ∈ Icc (t₀ - 3 * H) (t₀ + 3 * H), HasDerivAt (fun v => φ v (t₀ + u) z)
      ((φ v (t₀ + u) z).2, RepulsiveChaos.E f v (φ v (t₀ + u) z).1) v :=
    fun v hv => hφ.deriv (t₀ + u) hw_win v (hwin v hv) z
  have hb : ∀ v ∈ Icc (t₀ - 3 * H) (t₀ + 3 * H), HasDerivAt (fun v => φ v (t₀ + u) z')
      ((φ v (t₀ + u) z').2, RepulsiveChaos.E f v (φ v (t₀ + u) z').1) v :=
    fun v hv => hφ.deriv (t₀ + u) hw_win v (hwin v hv) z'
  have h0 : ‖φ (t₀ + u) (t₀ + u) z - φ (t₀ + u) (t₀ + u) z'‖ ≤ ‖z - z'‖ := by
    rw [hself z, hself z']
  have hM := gf_gron_all K (t₀ - 3 * H) (t₀ + 3 * H) (t₀ + u) (‖z - z'‖) hK1 (norm_nonneg _)
    (fun v => φ v (t₀ + u) z) (fun v => φ v (t₀ + u) z') (fun v x => RepulsiveChaos.E f v x)
    hu_J ha hb hF h0
  beta_reduce at hM
  have hM' : ∀ v ∈ Icc (t₀ - 3 * H) (t₀ + 3 * H),
      ‖φ v (t₀ + u) z - φ v (t₀ + u) z'‖ ≤ 2 * ‖z - z'‖ := by
    intro v hv
    have h := hM v hv
    have e6 : (t₀ + 3 * H) - (t₀ - 3 * H) = 6 * H := by ring
    rw [e6] at h
    rw [e6] at hexp_bd
    have hexp2 : Real.exp (K * (6 * H)) ≤ 2 := by linarith
    have := mul_le_mul_of_nonneg_left hexp2 (norm_nonneg (z - z'))
    linarith
  have hdr := gf_drift K (t₀ - 3 * H) (t₀ + 3 * H) (t₀ + u) (2 * ‖z - z'‖) hK1
    (fun v => φ v (t₀ + u) z) (fun v => φ v (t₀ + u) z') (fun v x => RepulsiveChaos.E f v x)
    hu_J ha hb hF hM' (t₀ + u') hu'_J
  beta_reduce at hdr
  obtain ⟨hdv2, hdv1⟩ := hdr
  rw [hself z, hself z'] at hdv2 hdv1
  have e : t₀ + u' - (t₀ + u) = u' - u := by ring
  have e6 : (t₀ + 3 * H) - (t₀ - 3 * H) = 6 * H := by ring
  rw [e] at hdv2 hdv1
  rw [e6] at hdv1
  have hs : |u' - u| ≤ 3 * H := abs_le.2 ⟨by linarith [hu.2, hu'.1], by linarith [hu'.2, hu.1]⟩
  have hd : 0 ≤ ‖z - z'‖ := norm_nonneg _
  show ‖(φ (t₀ + u') (t₀ + u) z - φ (t₀ + u') (t₀ + u) z').1 - ((z - z').1 + (u' - u) • (z - z').2)‖ ≤
      36 * K * H ^ 2 * ‖z - z'‖ ∧
    ‖(φ (t₀ + u') (t₀ + u) z - φ (t₀ + u') (t₀ + u) z').2 - (z - z').2‖ ≤ 36 * K * H * ‖z - z'‖
  constructor
  · have hX : (φ (t₀ + u') (t₀ + u) z - φ (t₀ + u') (t₀ + u) z').1 - ((z - z').1 + (u' - u) • (z - z').2)
        = (φ (t₀ + u') (t₀ + u) z - φ (t₀ + u') (t₀ + u) z').1 - (z - z').1 - (u' - u) • (z - z').2 := by
      abel
    rw [hX]
    refine le_trans hdv1 ?_
    have hA : K * (2 * ‖z - z'‖) * (6 * H) * |u' - u| ≤ K * (2 * ‖z - z'‖) * (6 * H) * (3 * H) :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg (mul_nonneg hK0 (by linarith)) (by linarith))
    nlinarith [hA]
  · refine le_trans hdv2 ?_
    have hA : K * (2 * ‖z - z'‖) * |u' - u| ≤ K * (2 * ‖z - z'‖) * (3 * H) :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg hK0 (by linarith))
    nlinarith [hA, mul_nonneg hK0 (mul_nonneg hH.le hd)]

end ChaosF.Proofs

end
