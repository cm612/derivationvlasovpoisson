module
public import ThermalChaos.Stop.Flux.TwoPairs
public import ThermalChaos.Stop.Shared.Path
public import ThermalChaos.Stop.Shared.LastExit
public import ThermalChaos.Stop.Definition

/-! Gate E2b, ST-7.  Plan lemma `twoPairs_det` (deterministic part of A9, TeX L652-662): at the exit through
two close pairs the relative speed of the two pairs integrates to at least `q`, while both distances are `≤ 3q`.
Route: `last_exit` on `f = max(r_ij, r_kl)` with levels `3q` (start, `> 4q`) and `2q` (exit), `pair_path_length`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem liveFlow_zero {N : ℕ} (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Z : Config g N)
    (hs : survives g s 0 Z) : liveFlow g s 0 Z = Z := by
  obtain ⟨_, S, hS, γ, hγ⟩ := hs
  have h0 : liveLift g s 0 Z = FlowProofs.liftConfig g Z := by
    rw [FlowProofs.liveLift_eq_liftFlow, FlowProofs.fb_liftFlow_eq g hg s (FlowProofs.liftConfig g Z) S γ hγ 0
      ⟨le_rfl, hγ.1.le⟩ ⟨le_rfl, S, hS, γ, hγ⟩, hγ.2.1]
    rfl
  change FlowProofs.projectConfig g (liveLift g s 0 Z) = Z
  rw [h0]
  exact FlowProofs.fd_project_lift g Z

/-- Two distinct pairs `(x,y)`, `(k,l)` of the speed sum: each summand bounds the speed of its own pair. -/
theorem twoPairSpeed_ge_pair {N : ℕ} (g : Geometry) (Y : Config g N) (i j k l : Fin N)
    (hij : i < j) (hkl : k < l) (hne : i ≠ k ∨ j ≠ l)
    (h1 : pairDist g (configPos Y) i j ≤ 3 * q N) (h2 : pairDist g (configPos Y) k l ≤ 3 * q N) :
    ENNReal.ofReal ‖(Y i).2 - (Y j).2‖ ≤ twoPairSpeed g Y := by
  have hF : ENNReal.ofReal ‖(Y i).2 - (Y j).2‖ ≤
      (if (i ≠ k ∨ j ≠ l) ∧ pairDist g (configPos Y) i j ≤ 3 * q N ∧
          pairDist g (configPos Y) k l ≤ 3 * q N then
        ENNReal.ofReal (‖(Y i).2 - (Y j).2‖ + ‖(Y k).2 - (Y l).2‖) else 0) := by
    rw [if_pos ⟨hne, h1, h2⟩]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (norm_nonneg _))
  unfold twoPairSpeed
  calc ENNReal.ofReal ‖(Y i).2 - (Y j).2‖
      ≤ _ := hF
    _ ≤ ∑ l ∈ Finset.Ioi k, (if (i ≠ k ∨ j ≠ l) ∧ pairDist g (configPos Y) i j ≤ 3 * q N ∧
          pairDist g (configPos Y) k l ≤ 3 * q N then
        ENNReal.ofReal (‖(Y i).2 - (Y j).2‖ + ‖(Y k).2 - (Y l).2‖) else 0) :=
      Finset.single_le_sum (f := fun l => if (i ≠ k ∨ j ≠ l) ∧ pairDist g (configPos Y) i j ≤ 3 * q N ∧
          pairDist g (configPos Y) k l ≤ 3 * q N then
        ENNReal.ofReal (‖(Y i).2 - (Y j).2‖ + ‖(Y k).2 - (Y l).2‖) else 0)
        (fun _ _ => zero_le) (Finset.mem_Ioi.2 hkl)
    _ ≤ ∑ k, ∑ l ∈ Finset.Ioi k, _ :=
      Finset.single_le_sum (f := fun k => ∑ l ∈ Finset.Ioi k, (if (i ≠ k ∨ j ≠ l) ∧ pairDist g (configPos Y) i j ≤ 3 * q N ∧
          pairDist g (configPos Y) k l ≤ 3 * q N then
        ENNReal.ofReal (‖(Y i).2 - (Y j).2‖ + ‖(Y k).2 - (Y l).2‖) else 0))
        (fun _ _ => zero_le) (Finset.mem_univ k)
    _ ≤ ∑ j ∈ Finset.Ioi i, ∑ k, ∑ l ∈ Finset.Ioi k, _ :=
      Finset.single_le_sum (f := fun j => ∑ k, ∑ l ∈ Finset.Ioi k, (if (i ≠ k ∨ j ≠ l) ∧ pairDist g (configPos Y) i j ≤ 3 * q N ∧
          pairDist g (configPos Y) k l ≤ 3 * q N then
        ENNReal.ofReal (‖(Y i).2 - (Y j).2‖ + ‖(Y k).2 - (Y l).2‖) else 0))
        (fun _ _ => zero_le) (Finset.mem_Ioi.2 hij)
    _ ≤ ∑ i, ∑ j ∈ Finset.Ioi i, ∑ k, ∑ l ∈ Finset.Ioi k, _ :=
      Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.Ioi i, ∑ k, ∑ l ∈ Finset.Ioi k, (if (i ≠ k ∨ j ≠ l) ∧ pairDist g (configPos Y) i j ≤ 3 * q N ∧
          pairDist g (configPos Y) k l ≤ 3 * q N then
        ENNReal.ofReal (‖(Y i).2 - (Y j).2‖ + ‖(Y k).2 - (Y l).2‖) else 0))
        (fun _ _ => zero_le) (Finset.mem_univ i)

/-- If a pair is at distance `3q` at `s₁` and `≤ 2q` at `te`, its relative speed integrates to `≥ q`. -/
theorem pair_hit_bound (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (hN : 2 ≤ N)
    (Z : Config g N) (te s₁ : ℝ) (hte : 0 < te) (hs₁ : 0 ≤ s₁) (hst : s₁ ≤ te) (hsurv : survives g s te Z)
    (x y : Fin N) (hr1 : pairDist g (configPos (liveFlow g s s₁ Z)) x y = 3 * q N)
    (hr2 : pairDist g (configPos (liveFlow g s te Z)) x y ≤ 2 * q N) (hq : 0 < q N) :
    ENNReal.ofReal (q N) ≤ ∫⁻ u in Icc s₁ te,
      ENNReal.ofReal ‖(liveFlow g s u Z x).2 - (liveFlow g s u Z y).2‖ := by
  have hT := FlowProofs.fb_trajectory_restrict g hg s N Z te hte hsurv
  have hab := pair_path_length g hg s hN Z s₁ te hs₁ hst hsurv x y
  rw [hr1] at hab
  have hreal : q N ≤ ∫ u in Icc s₁ te, ‖(liveFlow g s u Z x).2 - (liveFlow g s u Z y).2‖ := by
    have := (abs_le.1 hab).1
    linarith
  have hv : ContinuousOn (fun u => (liveLift g s u Z x).2 - (liveLift g s u Z y).2) (Icc 0 te) :=
    (traj_vel_continuousOn g s (FlowProofs.liftConfig g Z) te (fun t => liveLift g s t Z) hT x).sub
      (traj_vel_continuousOn g s (FlowProofs.liftConfig g Z) te (fun t => liveLift g s t Z) hT y)
  have hcont : ContinuousOn (fun u => ‖(liveFlow g s u Z x).2 - (liveFlow g s u Z y).2‖) (Icc s₁ te) :=
    (hv.norm).mono (Icc_subset_Icc hs₁ le_rfl)
  have hint : IntegrableOn (fun u => ‖(liveFlow g s u Z x).2 - (liveFlow g s u Z y).2‖) (Icc s₁ te) :=
    hcont.integrableOn_Icc
  calc ENNReal.ofReal (q N)
      ≤ ENNReal.ofReal (∫ u in Icc s₁ te, ‖(liveFlow g s u Z x).2 - (liveFlow g s u Z y).2‖) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = _ := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun u => norm_nonneg _))

/-- Plan lemma `twoPairs_det` (deterministic part of A9): at the exit through two close pairs, the
relative speed of the two pairs integrates to at least `q` before `τ_M`. -/
theorem twoPairs_det (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a : ℝ) (ρ : Position g → ℝ)
    (N : ℕ) (hN : 2 ≤ N) (M A T : ℝ) :
    ∀ Z ∈ exitEvent g s a ρ M A T N (fun _ Y => TwoClosePairs g (configPos Y)), ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧
      ENNReal.ofReal t ≤ stopTime g s a ρ M A Z ∧
      ENNReal.ofReal (q N) ≤ ∫⁻ u in Icc 0 t, twoPairSpeed g (liveFlow g s u Z) := by
  intro Z hZ
  obtain ⟨hI, te, hte0, hteT, hτ, hsurv, hc⟩ := hZ
  have hc' : TwoClosePairs g (configPos (liveFlow g s te Z)) := hc
  obtain ⟨i, j, k, l, hij, hkl, hne, hd1, hd2⟩ := hc'
  have hI4 := hI.2.2.2
  have hq : 0 < q N := by
    unfold q
    exact inv_pos.2 (by exact_mod_cast (by omega : 0 < N))
  have hte_pos : 0 < te := by
    rcases eq_or_lt_of_le hte0 with h | h
    · exfalso
      subst h
      rw [liveFlow_zero g hg s Z hsurv] at hd1
      have := hI4 i j hij.ne
      linarith
    · exact h
  have hT := FlowProofs.fb_trajectory_restrict g hg s N Z te hte_pos hsurv
  have hs0 : survives g s 0 Z := ⟨le_rfl, te, hte_pos, _, hT⟩
  set r1 : ℝ → ℝ := fun u => pairDist g (configPos (liveFlow g s u Z)) i j with hr1def
  set r2 : ℝ → ℝ := fun u => pairDist g (configPos (liveFlow g s u Z)) k l with hr2def
  have hc1 : ContinuousOn r1 (Icc 0 te) := pairDist_liveFlow_continuousOn g hg s Z te hte_pos hsurv i j
  have hc2 : ContinuousOn r2 (Icc 0 te) := pairDist_liveFlow_continuousOn g hg s Z te hte_pos hsurv k l
  set f : ℝ → ℝ := fun u => max (r1 u) (r2 u) with hfdef
  have hfc : ContinuousOn f (Icc 0 te) :=
    (continuous_fst.max continuous_snd).comp_continuousOn (hc1.prodMk hc2)
  have hf0 : 3 * q N ≤ f 0 := by
    have h1 : r1 0 = pairDist g (configPos Z) i j := by
      show pairDist g (configPos (liveFlow g s 0 Z)) i j = _
      rw [liveFlow_zero g hg s Z hs0]
    have := hI4 i j hij.ne
    exact le_max_of_le_left (by rw [show (3:ℝ) * q N = 3 * q N from rfl]; linarith)
  have hf1 : f te ≤ 2 * q N := max_le hd1 hd2
  obtain ⟨s₁, hs₁0, hst, hfs, hle⟩ := last_exit f hte_pos.le hfc hf0 hf1 (by linarith)
  have hle' : ∀ u ∈ Icc s₁ te, pairDist g (configPos (liveFlow g s u Z)) i j ≤ 3 * q N ∧
      pairDist g (configPos (liveFlow g s u Z)) k l ≤ 3 * q N := fun u hu => max_le_iff.1 (hle u hu)
  refine ⟨te, hte0, hteT, hτ.ge, ?_⟩
  calc ENNReal.ofReal (q N)
      ≤ ∫⁻ u in Icc s₁ te, twoPairSpeed g (liveFlow g s u Z) := by
        rcases max_choice (r1 s₁) (r2 s₁) with h | h
        · have hr1 : r1 s₁ = 3 * q N := h.symm.trans hfs
          have hb := pair_hit_bound g hg s hN Z te s₁ hte_pos hs₁0 hst hsurv i j hr1 hd1 hq
          refine hb.trans (setLIntegral_mono' measurableSet_Icc (fun u hu => ?_))
          exact twoPairSpeed_ge_pair g (liveFlow g s u Z) i j k l hij hkl hne
            (hle' u hu).1 (hle' u hu).2
        · have hr2 : r2 s₁ = 3 * q N := h.symm.trans hfs
          have hb := pair_hit_bound g hg s hN Z te s₁ hte_pos hs₁0 hst hsurv k l hr2 hd2 hq
          refine hb.trans (setLIntegral_mono' measurableSet_Icc (fun u hu => ?_))
          have hne' : k ≠ i ∨ l ≠ j := by
            rcases hne with h' | h'
            · exact Or.inl (Ne.symm h')
            · exact Or.inr (Ne.symm h')
          exact twoPairSpeed_ge_pair g (liveFlow g s u Z) k l i j hkl hij hne'
            (hle' u hu).2 (hle' u hu).1
    _ ≤ ∫⁻ u in Icc 0 te, twoPairSpeed g (liveFlow g s u Z) :=
        lintegral_mono_set (Icc_subset_Icc hs₁0 le_rfl)

end ThermalChaos.StopProofs
