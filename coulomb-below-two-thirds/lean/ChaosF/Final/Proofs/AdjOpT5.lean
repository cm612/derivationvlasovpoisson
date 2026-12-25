module

public import ChaosF.Final.Proofs.AdjOpT1
public import ChaosF.Final.Proofs.AdjOpT3
public import ChaosF.Final.Proofs.AdjOpT4
public import RepulsiveChaos.Final.Example.Jet
public import RepulsiveChaos.Final.Example.HolderJet

/-! # ADJ-OP (T5): joint continuity, jet assembly and `adj_opT_ii` (part (ii) of J2)

Joint continuity from continuity in `u` and a uniform Lipschitz bound in `x`; then
`jet_of_holder_uniform` (`β = 1/2`, `m = 4`) and `jet_mono_exponent` (to `β = 0`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

theorem adj_opT_joint {ι : Type} [TopologicalSpace ι] (G : ι → Pos → ℝ) (L : ℝ)
    (hc : ∀ x : Pos, Continuous (fun u : ι => G u x))
    (hL : ∀ (u : ι) (x x' : Pos), |G u x - G u x'| ≤ L * ‖x - x'‖) :
    Continuous (fun p : ι × Pos => G p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u₀, x₀⟩
  have c1 : Tendsto (fun p : ι × Pos => L * ‖p.2 - x₀‖) (𝓝 (u₀, x₀)) (𝓝 0) := by
    have hcont : Continuous (fun p : ι × Pos => L * ‖p.2 - x₀‖) := by fun_prop
    simpa using hcont.tendsto (u₀, x₀)
  have c2 : Tendsto (fun p : ι × Pos => ‖G p.1 x₀ - G u₀ x₀‖) (𝓝 (u₀, x₀)) (𝓝 0) := by
    have hcont : Continuous (fun p : ι × Pos => ‖G p.1 x₀ - G u₀ x₀‖) :=
      (((hc x₀).comp continuous_fst).sub continuous_const).norm
    simpa using hcont.tendsto (u₀, x₀)
  have hT := c1.add c2
  rw [add_zero] at hT
  have hbd : ∀ p : ι × Pos, dist (G p.1 p.2) (G u₀ x₀) ≤
      L * ‖p.2 - x₀‖ + ‖G p.1 x₀ - G u₀ x₀‖ := by
    intro p
    rw [dist_eq_norm]
    calc ‖G p.1 p.2 - G u₀ x₀‖
        = ‖(G p.1 p.2 - G p.1 x₀) + (G p.1 x₀ - G u₀ x₀)‖ := by congr 1; ring
      _ ≤ ‖G p.1 p.2 - G p.1 x₀‖ + ‖G p.1 x₀ - G u₀ x₀‖ := norm_add_le _ _
      _ ≤ L * ‖p.2 - x₀‖ + ‖G p.1 x₀ - G u₀ x₀‖ := by
          refine add_le_add ?_ le_rfl
          rw [Real.norm_eq_abs]
          exact hL p.1 p.2 x₀
  unfold ContinuousAt
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun p => dist_nonneg) hbd hT

/-- Clamp of `t` to the window `adj_I T pad` (defined when the window is nonempty). -/
noncomputable def adj_opT_clamp (T pad t : ℝ) : ℝ := max (-(pad / 2)) (min t (T + pad / 2))

theorem adj_opT_clamp_mem {T pad : ℝ} (hab : -(pad / 2) ≤ T + pad / 2) (t : ℝ) :
    adj_opT_clamp T pad t ∈ adj_I T pad :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

theorem adj_opT_clamp_cont (T pad : ℝ) : Continuous (adj_opT_clamp T pad) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem adj_opT_clamp_of_mem {T pad t : ℝ} (ht : t ∈ adj_I T pad) : adj_opT_clamp T pad t = t := by
  obtain ⟨h1, h2⟩ := (show -(pad / 2) ≤ t ∧ t ≤ T + pad / 2 from ht)
  unfold adj_opT_clamp
  rw [min_eq_left h2, max_eq_right h1]

theorem adj_opT_jet_main {a b : ℝ} {g : ℝ → Pos → ℝ}
    (hc : Continuous fun p : ℝ × Pos => g p.1 p.2) (K : ℝ)
    (hd : ∀ t ∈ Icc a b, ContDiff ℝ 4 (g t))
    (hb : ∀ t ∈ Icc a b, ∀ j, 1 ≤ j → j ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ j (g t) x‖ ≤ K)
    (hH : ∀ t ∈ Icc a b, ∀ x y : Pos, ‖x - y‖ ≤ 1 →
      ‖iteratedFDeriv ℝ 4 (g t) x - iteratedFDeriv ℝ 4 (g t) y‖ ≤ K * ‖x - y‖ ^ (1 / 2 : ℝ)) :
    JetH unitW 0 4 ℝ (fun t : Icc a b => g t) :=
  jet_mono_exponent (le_refl (0 : ℝ)) (by norm_num) 4
    (jet_of_holder_uniform (β := 1 / 2) (by norm_num) (by norm_num) (m := 4) (by norm_num) hc K hd hb hH)

set_option maxHeartbeats 400000 in
/-- **ADJ-OP (ii)**: `G_φ` is a jet of order four (weight `unitW`, `β = 0`) on the window, for bounded jet tests `φ`. -/
theorem adj_opT_ii (T pad : ℝ) (f : ℝ → Phase → ℝ) (hD : adj_Data T pad f) (hpad : 0 < pad) :
    ∀ φ : ℝ → Phase → ℝ, (∃ B : ℝ, ∀ u ∈ adj_I T pad, ∀ z : Phase, |φ u z| ≤ B) →
      JetH unitW 0 4 ℝ (fun (u : ↥(adj_I T pad)) (z : Phase) => φ (u : ℝ) z) →
      JetH unitW 0 4 ℝ (fun (u : ↥(adj_I T pad)) (x : Pos) => adj_kernelConvolution (adj_testCurrent f φ (u : ℝ)) x) := by
  intro φ hB hφ
  obtain ⟨B, hB⟩ := hB
  obtain ⟨K₁, hK₁⟩ := adj_opT_jet_bound 0 4 hφ
  have hdiff : ∀ u : ↥(adj_I T pad), ContDiff ℝ 4 (φ u) := fun u => adj_opT_jet_contDiff unitW 0 4 hφ u
  have hfd : Continuous (fun p : ↥(adj_I T pad) × Phase => fderiv ℝ (φ p.1) p.2) :=
    (adj_opT_jet_succ 0 3 hφ).2
  set M := max (max B K₁) 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hBM : B ≤ M := (le_max_left B K₁).trans (le_max_left _ _)
  have hKM : K₁ ≤ M := (le_max_right B K₁).trans (le_max_left _ _)
  have hMb : ∀ u ∈ adj_I T pad, ∀ j : ℕ, j ≤ 4 → ∀ z : Phase, ‖iteratedFDeriv ℝ j (φ u) z‖ ≤ M := by
    intro u hu j hj z
    rcases Nat.eq_zero_or_pos j with h0 | hj1
    · subst h0
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (hB u hu z).trans hBM
    · exact (hK₁ ⟨u, hu⟩ j hj1 hj z).trans hKM
  have hP : adj_PhiT T pad φ M :=
    { M0 := hM0
      d1 := fun u hu => (hdiff ⟨u, hu⟩).of_le (by norm_num)
      c1 := fun z => continuousOn_iff_continuous_restrict.2
        (hfd.comp (continuous_id.prodMk (continuous_const (y := z))))
      b1 := fun u hu z => by
        have := hMb u hu 1 (by norm_num) z
        rwa [norm_iteratedFDeriv_one] at this }
  obtain ⟨C₁, hC₁, hop⟩ := adj_op_i hD hpad
  have hGcd : ∀ u ∈ adj_I T pad, ContDiff ℝ 4 (fun x : Pos => adj_kernelConvolution (adj_testCurrent f φ u) x) ∧
      ∀ j : ℕ, j ≤ 4 → ∀ x : Pos,
        ‖iteratedFDeriv ℝ j (fun x : Pos => adj_kernelConvolution (adj_testCurrent f φ u) x) x‖ ≤ C₁ * M :=
    fun u hu => hop u hu (φ u) M (hdiff ⟨u, hu⟩) (hMb u hu)
  have hLip : ∀ u ∈ adj_I T pad, ∀ x x' : Pos,
      |adj_kernelConvolution (adj_testCurrent f φ u) x - adj_kernelConvolution (adj_testCurrent f φ u) x'|
        ≤ C₁ * M * ‖x - x'‖ := by
    intro u hu x x'
    have hL := (convex_univ : Convex ℝ (univ : Set Pos)).norm_image_sub_le_of_norm_fderiv_le
      (f := fun y : Pos => adj_kernelConvolution (adj_testCurrent f φ u) y)
      (fun z _ => ((hGcd u hu).1.differentiable (by norm_num)) z)
      (fun z _ => by
        rw [← norm_iteratedFDeriv_one]
        exact (hGcd u hu).2 1 (by norm_num) z)
      (mem_univ x') (mem_univ x)
    rw [← Real.norm_eq_abs]
    exact hL
  obtain ⟨C₀, hC₀, hol⟩ := adj_opT_holder hD hpad
  set K' := max (C₁ * M) (C₀ * M) with hK'def
  have hK'1 : C₁ * M ≤ K' := le_max_left _ _
  have hK'2 : C₀ * M ≤ K' := le_max_right _ _
  by_cases hab : -(pad / 2) ≤ T + pad / 2
  · have hc : Continuous fun p : ℝ × Pos => adj_kernelConvolution
        (adj_testCurrent f φ (adj_opT_clamp T pad p.1)) p.2 :=
      adj_opT_joint (ι := ℝ) (fun (t : ℝ) (x : Pos) => adj_kernelConvolution
          (adj_testCurrent f φ (adj_opT_clamp T pad t)) x) (C₁ * M)
        (fun x => (adj_opT_G_cont_u hD hpad hP x).comp_continuous (adj_opT_clamp_cont T pad)
          (adj_opT_clamp_mem hab))
        (fun t x x' => hLip _ (adj_opT_clamp_mem hab t) x x')
    have hd : ∀ t ∈ Icc (-(pad / 2)) (T + pad / 2), ContDiff ℝ 4 (fun x : Pos => adj_kernelConvolution
        (adj_testCurrent f φ (adj_opT_clamp T pad t)) x) :=
      fun t ht => by rw [adj_opT_clamp_of_mem ht]; exact (hGcd t ht).1
    have hb : ∀ t ∈ Icc (-(pad / 2)) (T + pad / 2), ∀ j, 1 ≤ j → j ≤ 4 → ∀ x : Pos,
        ‖iteratedFDeriv ℝ j (fun x : Pos => adj_kernelConvolution
          (adj_testCurrent f φ (adj_opT_clamp T pad t)) x) x‖ ≤ K' :=
      fun t ht j _ hj x => by
        rw [adj_opT_clamp_of_mem ht]
        exact ((hGcd t ht).2 j hj x).trans hK'1
    have hH : ∀ t ∈ Icc (-(pad / 2)) (T + pad / 2), ∀ x y : Pos, ‖x - y‖ ≤ 1 →
        ‖iteratedFDeriv ℝ 4 (fun x : Pos => adj_kernelConvolution
          (adj_testCurrent f φ (adj_opT_clamp T pad t)) x) x -
          iteratedFDeriv ℝ 4 (fun x : Pos => adj_kernelConvolution
          (adj_testCurrent f φ (adj_opT_clamp T pad t)) x) y‖ ≤ K' * ‖x - y‖ ^ (1 / 2 : ℝ) :=
      fun t ht x y hxy => by
        rw [adj_opT_clamp_of_mem ht]
        exact (hol t ht (φ t) M (hdiff ⟨t, ht⟩) (hMb t ht) x y hxy).trans
          (mul_le_mul_of_nonneg_right hK'2 (Real.rpow_nonneg (norm_nonneg _) _))
    have hJ : JetH unitW 0 4 ℝ (fun (t : Icc (-(pad / 2)) (T + pad / 2)) (x : Pos) =>
        adj_kernelConvolution (adj_testCurrent f φ (adj_opT_clamp T pad t)) x) :=
      adj_opT_jet_main (g := fun t x => adj_kernelConvolution
        (adj_testCurrent f φ (adj_opT_clamp T pad t)) x) (K := K') hc hd hb hH
    have hfam : (fun (t : Icc (-(pad / 2)) (T + pad / 2)) (x : Pos) => adj_kernelConvolution
        (adj_testCurrent f φ (adj_opT_clamp T pad (t : ℝ))) x) =
        (fun (t : ↥(adj_I T pad)) (x : Pos) => adj_kernelConvolution
          (adj_testCurrent f φ (t : ℝ)) x) := by
      funext t x
      rw [adj_opT_clamp_of_mem t.2]
    rw [hfam] at hJ
    exact hJ
  · have hempty : ∀ t : ↥(adj_I T pad), False := fun t =>
      hab ((show (t : ℝ) ∈ Icc (-(pad / 2)) (T + pad / 2) from t.2).1.trans
        (show (t : ℝ) ∈ Icc (-(pad / 2)) (T + pad / 2) from t.2).2)
    have hJ := adj_opT_jet_main (g := fun _ _ => (0 : ℝ)) (K := 0) (a := -(pad / 2)) (b := T + pad / 2)
      continuous_const (fun t ht => absurd (ht.1.trans ht.2) hab)
      (fun t ht => absurd (ht.1.trans ht.2) hab) (fun t ht => absurd (ht.1.trans ht.2) hab)
    have hfam : (fun (u : ↥(adj_I T pad)) (x : Pos) => adj_kernelConvolution (adj_testCurrent f φ (u : ℝ)) x) =
        (fun (_ : ↥(adj_I T pad)) (_ : Pos) => (0 : ℝ)) :=
      funext fun u => funext fun _ => (hempty u).elim
    rw [hfam]
    exact hJ

end ChaosF.Proofs
