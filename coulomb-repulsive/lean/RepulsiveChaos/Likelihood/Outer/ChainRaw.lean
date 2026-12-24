module
public import RepulsiveChaos.Likelihood.Outer.ChainIntegral

/-! A05: the raw score transported from one fixed base time has a jointly
continuous mark derivative, uniformly bounded on a compact time window. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

theorem outer_pair_raw_bound (S : Phase → Pos) (K : Pos → Pos) (Φ : Phase → Phase)
    {C M B L : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hS : ∀ z, ‖S z‖ ≤ C) (hK : ∀ x, ‖K x‖ ≤ M)
    (hSl : ∀ a b, ‖S a-S b‖ ≤ C*‖a-b‖)
    (hKl : ∀ a b, ‖K a-K b‖ ≤ B*‖a-b‖)
    (hΦl : ∀ a b, ‖Φ a-Φ b‖ ≤ L*‖a-b‖) :
    let F := fun p : PairPhase => inner ℝ (S (Φ p.1)-S (Φ p.2)) (K ((Φ p.1).1-(Φ p.2).1))
    (∀ p, ‖F p‖ ≤ 2*C*M) ∧
    (∀ p, ‖fderiv ℝ F p‖ ≤ 2*C*L*M+4*C*B*L) := by
  let A := fun p : PairPhase => S (Φ p.1)-S (Φ p.2)
  let W := fun p : PairPhase => (Φ p.1).1-(Φ p.2).1
  let V := fun p : PairPhase => K (W p)
  let F := fun p : PairPhase => inner ℝ (A p) (V p)
  change (∀ p, ‖F p‖ ≤ 2*C*M) ∧ (∀ p, ‖fderiv ℝ F p‖ ≤ 2*C*L*M+4*C*B*L)
  have hA (p : PairPhase) : ‖A p‖ ≤ 2*C := by
    exact (norm_sub_le _ _).trans (by linarith [hS (Φ p.1),hS (Φ p.2)])
  have hV (p : PairPhase) : ‖V p‖ ≤ M := hK _
  have hp1 (p q : PairPhase) : ‖p.1-q.1‖ ≤ ‖p-q‖ := norm_fst_le (p-q)
  have hp2 (p q : PairPhase) : ‖p.2-q.2‖ ≤ ‖p-q‖ := norm_snd_le (p-q)
  have hφ1 (p q : PairPhase) : ‖Φ p.1-Φ q.1‖ ≤ L*‖p-q‖ :=
    (hΦl _ _).trans (mul_le_mul_of_nonneg_left (hp1 p q) hL)
  have hφ2 (p q : PairPhase) : ‖Φ p.2-Φ q.2‖ ≤ L*‖p-q‖ :=
    (hΦl _ _).trans (mul_le_mul_of_nonneg_left (hp2 p q) hL)
  have hAl (p q : PairPhase) : ‖A p-A q‖ ≤ (2*C*L)*‖p-q‖ := by
    have h1 := (hSl (Φ p.1) (Φ q.1)).trans (mul_le_mul_of_nonneg_left (hφ1 p q) hC)
    have h2 := (hSl (Φ p.2) (Φ q.2)).trans (mul_le_mul_of_nonneg_left (hφ2 p q) hC)
    change ‖S (Φ p.1)-S (Φ p.2)-(S (Φ q.1)-S (Φ q.2))‖ ≤ _
    rw [show S (Φ p.1)-S (Φ p.2)-(S (Φ q.1)-S (Φ q.2)) =
      (S (Φ p.1)-S (Φ q.1))-(S (Φ p.2)-S (Φ q.2)) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hWl (p q : PairPhase) : ‖W p-W q‖ ≤ (2*L)*‖p-q‖ := by
    have h1 := (norm_fst_le (Φ p.1-Φ q.1)).trans (hφ1 p q)
    have h2 := (norm_fst_le (Φ p.2-Φ q.2)).trans (hφ2 p q)
    change ‖(Φ p.1).1-(Φ p.2).1-((Φ q.1).1-(Φ q.2).1)‖ ≤ _
    rw [show (Φ p.1).1-(Φ p.2).1-((Φ q.1).1-(Φ q.2).1) =
      ((Φ p.1).1-(Φ q.1).1)-((Φ p.2).1-(Φ q.2).1) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hVl (p q : PairPhase) : ‖V p-V q‖ ≤ B*((2*L)*‖p-q‖) :=
    (hKl _ _).trans (mul_le_mul_of_nonneg_left (hWl p q) hB)
  refine ⟨fun p => (norm_inner_le_norm _ _).trans
    (mul_le_mul (hA p) (hV p) (norm_nonneg _) (by positivity)),?_⟩
  intro q
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards with p
  change ‖inner ℝ (A p) (V p)-inner ℝ (A q) (V q)‖ ≤ _
  have hinner (a b c d : Pos) : inner ℝ a c - inner ℝ b d =
      inner ℝ (a-b) c + inner ℝ b (c-d) := by
    simp only [inner_sub_left,inner_sub_right]; ring
  rw [hinner]
  calc
    _ ≤ ‖inner ℝ (A p-A q) (V p)‖+‖inner ℝ (A q) (V p-V q)‖ := norm_add_le _ _
    _ ≤ ‖A p-A q‖*‖V p‖+‖A q‖*‖V p-V q‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ (2*C*L*‖p-q‖)*M+(2*C)*(B*((2*L)*‖p-q‖)) :=
      add_le_add (mul_le_mul (hAl p q) (hV p) (norm_nonneg _) (by positivity))
        (mul_le_mul (hA q) (hVl p q) (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- The jointly smooth raw score in time and both initial marks. -/
theorem outer_base_raw_C1 {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hK : ContDiff ℝ 1 K)
    {ψ : ℝ → ℝ → Phase → Phase}
    (hψC : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => ψ p.1 p.2.1 p.2.2)) (t : ℝ) :
    ContDiffOn ℝ 1 (fun p : ℝ × PairPhase =>
      pairScore f K p.1 (ψ p.1 t p.2.1) (ψ p.1 t p.2.2)) (paddedWindow T pad ×ˢ univ) := by
  let S : Set (ℝ × PairPhase) := paddedWindow T pad ×ˢ univ
  let a : ℝ × PairPhase → Phase := fun p => ψ p.1 t p.2.1
  let b : ℝ × PairPhase → Phase := fun p => ψ p.1 t p.2.2
  have ha : ContDiff ℝ 1 a := hψC.comp
    (contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_fst.comp contDiff_snd)))
  have hb : ContDiff ℝ 1 b := hψC.comp
    (contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)))
  have hs : ContDiffOn ℝ 1 (fun p : ℝ × Phase => score f p.1 p.2)
      (paddedWindow T pad ×ˢ (univ : Set Phase)) := (outer_score_smooth hf).of_le (by norm_num)
  have hsa : ContDiffOn ℝ 1 (fun p => score f p.1 (a p)) S :=
    hs.comp ((contDiff_fst.prodMk ha).contDiffOn) (fun p hp => ⟨hp.1,mem_univ _⟩)
  have hsb : ContDiffOn ℝ 1 (fun p => score f p.1 (b p)) S :=
    hs.comp ((contDiff_fst.prodMk hb).contDiffOn) (fun p hp => ⟨hp.1,mem_univ _⟩)
  have hk : ContDiff ℝ 1 (fun p => K ((a p).1-(b p).1)) :=
    hK.comp ((contDiff_fst.comp ha).sub (contDiff_fst.comp hb))
  exact (hsa.sub hsb).inner ℝ hk.contDiffOn

/-- Clamp the integration time to a compact subset of the padded interval.
The two-mark derivative is still genuine, including at clamped times. -/
theorem outer_base_raw_continuous {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hK : ContDiff ℝ 1 K)
    {ψ : ℝ → ℝ → Phase → Phase}
    (hψC : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => ψ p.1 p.2.1 p.2.2)) (t : ℝ)
    {k : ℝ → ℝ} (hk : Continuous k) (hkW : ∀ s, k s ∈ paddedWindow T pad) :
    let U := fun (s : ℝ) (p : PairPhase) =>
      pairScore f K (k s) (ψ (k s) t p.1) (ψ (k s) t p.2)
    let D := fun s p => fderiv ℝ (U s) p
    Continuous (Function.uncurry U) ∧ Continuous (Function.uncurry D) ∧
    ∀ s p, HasFDerivAt (U s) (D s p) p := by
  dsimp only
  let F : ℝ × PairPhase → ℝ := fun p =>
    pairScore f K p.1 (ψ p.1 t p.2.1) (ψ p.1 t p.2.2)
  let U := fun (s : ℝ) (p : PairPhase) => F (k s,p)
  let D := fun s p => fderiv ℝ (U s) p
  have hF : ContDiffOn ℝ 1 F (paddedWindow T pad ×ˢ univ) := outer_base_raw_C1 hf hK hψC t
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set PairPhase)) := isOpen_Ioo.prod isOpen_univ
  have hDF := (hF.fderiv_of_isOpen hopen (show 0+1 ≤ 1 by norm_num)).continuousOn
  let L : ((ℝ × PairPhase) →L[ℝ] ℝ) →L[ℝ] PairDual :=
    (ContinuousLinearMap.compL ℝ PairPhase (ℝ × PairPhase) ℝ).flip
      (ContinuousLinearMap.inr ℝ ℝ PairPhase)
  let mp : ℝ × PairPhase → ℝ × PairPhase := fun p => (k p.1,p.2)
  have hm : Continuous mp := (hk.comp continuous_fst).prodMk continuous_snd
  have hmaps : ∀ p, mp p ∈ paddedWindow T pad ×ˢ (univ : Set PairPhase) :=
    fun p => ⟨hkW _,mem_univ _⟩
  have hdc : Continuous (fun p => L (fderiv ℝ F (mp p))) :=
    L.continuous.comp (hDF.comp_continuous hm hmaps)
  have hderiv (s : ℝ) (p : PairPhase) :
      HasFDerivAt (U s) (L (fderiv ℝ F (mp (s,p)))) p := by
    have hFD := ((hF.contDiffAt (hopen.mem_nhds (hmaps (s,p)))).differentiableAt one_ne_zero).hasFDerivAt
    exact hFD.comp p (hasFDerivAt_prodMk_right (k s) p)
  change Continuous (Function.uncurry U) ∧ Continuous (Function.uncurry D) ∧ _
  refine ⟨hF.continuousOn.comp_continuous hm hmaps,?_,?_⟩
  · convert hdc using 1
    funext p
    exact (hderiv p.1 p.2).fderiv
  · intro s p
    exact (hderiv s p).differentiableAt.hasFDerivAt

end RepulsiveChaos
