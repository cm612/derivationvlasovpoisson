module

public import ChaosF.Section3.Proofs.RfDefs
public import ChaosF.Section3.Proofs.HistoryCont

/-! # Part F, Section 3: elementary facts on the trajectories and cells (FILE RfBase, prefix `rf_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {ζ : ℝ → ℝ} {ε T : ℝ} {γ : ℝ → Config N} {f₀ : ℝ → Fin N → Pos}

lemma rf_pos_contOn (h : Sparse.IsSystem ζ ε Finset.univ 0 T γ f₀) (i : Fin N) :
    ContinuousOn (fun u => (γ u i).1) (Icc 0 T) :=
  fun u hu => (h.position i (Finset.mem_univ _) u hu).continuousWithinAt

lemma rf_vel_contOn (h : Sparse.IsSystem ζ ε Finset.univ 0 T γ f₀) (i : Fin N) :
    ContinuousOn (fun u => (γ u i).2) (Icc 0 T) :=
  fun u hu => (h.velocity i (Finset.mem_univ _) u hu).continuousWithinAt

lemma rf_acc_contOn (hζ : Cutoff ζ) (hε : 0 < ε) (h : Sparse.IsSystem ζ ε Finset.univ 0 T γ (fun _ _ => 0))
    (i : Fin N) : ContinuousOn (rf_acc ζ ε γ i) (Icc 0 T) := by
  have hs : ContinuousOn (fun u => ∑ l ∈ Finset.univ.erase i, coreForce ζ ε ((γ u i).1 - (γ u l).1)) (Icc 0 T) := by
    refine continuousOn_finsetSum _ fun l hl => ?_
    intro u hu
    have hx : ContinuousWithinAt (fun u => (γ u i).1 - (γ u l).1) (Icc 0 T) u :=
      (rf_pos_contOn h i u hu).sub (rf_pos_contOn h l u hu)
    have hne : (γ u i).1 - (γ u l).1 ≠ 0 :=
      sub_ne_zero.2 (h.distinct u hu i (Finset.mem_univ _) l (Finset.mem_univ _)
        (Finset.mem_erase.1 hl).1.symm)
    exact (coreForce_contAt hζ.smooth.continuousOn hε hne).comp_continuousWithinAt
      (f := fun u => (γ u i).1 - (γ u l).1) hx
  exact (continuous_const_smul (charge N)).comp_continuousOn hs

lemma rf_acc_int (hζ : Cutoff ζ) (hε : 0 < ε) (h : Sparse.IsSystem ζ ε Finset.univ 0 T γ (fun _ _ => 0))
    (i : Fin N) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    IntervalIntegrable (fun u => ‖rf_acc ζ ε γ i u‖) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  exact ((rf_acc_contOn hζ hε h i).mono (Icc_subset_Icc ha hb)).norm

/-- The variation of the velocity is at most the integral of the acceleration. -/
lemma rf_vel_sub (hζ : Cutoff ζ) (hε : 0 < ε) (h : Sparse.IsSystem ζ ε Finset.univ 0 T γ (fun _ _ => 0))
    (i : Fin N) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ‖(γ b i).2 - (γ a i).2‖ ≤ ∫ u in a..b, ‖rf_acc ζ ε γ i u‖ := by
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have hd : ∀ u ∈ Ioo a b, HasDerivAt (fun v => (γ v i).2) (rf_acc ζ ε γ i u) u := by
    intro u hu
    have h1 := h.velocity i (Finset.mem_univ _) u (hsub (Ioo_subset_Icc_self hu))
    have e : (charge N • ∑ j ∈ Finset.univ.erase i, coreForce ζ ε ((γ u i).1 - (γ u j).1) + (0 : Pos)) =
        rf_acc ζ ε γ i u := by rw [add_zero]; rfl
    rw [e] at h1
    exact h1.hasDerivAt (Icc_mem_nhds (lt_of_le_of_lt ha hu.1) (lt_of_lt_of_le hu.2 hb))
  have hc : ContinuousOn (rf_acc ζ ε γ i) (uIcc a b) := by
    rw [uIcc_of_le hab]; exact (rf_acc_contOn hζ hε h i).mono hsub
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab ((rf_vel_contOn h i).mono hsub)
    hd hc.intervalIntegrable
  rw [← key]
  exact intervalIntegral.norm_integral_le_integral_norm hab

/-- The variation of the velocity between two points of an interval. -/
lemma rf_vel_osc (hζ : Cutoff ζ) (hε : 0 < ε) (h : Sparse.IsSystem ζ ε Finset.univ 0 T γ (fun _ _ => 0))
    (i : Fin N) {a b u u' : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) (hu : u ∈ Icc a b) (hu' : u' ∈ Icc a b) :
    ‖(γ u i).2 - (γ u' i).2‖ ≤ ∫ s in a..b, ‖rf_acc ζ ε γ i s‖ := by
  have key : ∀ x y : ℝ, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      ‖(γ y i).2 - (γ x i).2‖ ≤ ∫ s in a..b, ‖rf_acc ζ ε γ i s‖ := by
    intro x y hx hy hxy
    refine (rf_vel_sub hζ hε h i (ha.trans hx.1) hxy (hy.2.trans hb)).trans ?_
    refine intervalIntegral.integral_mono_interval hx.1 hxy hy.2
      (Eventually.of_forall fun _ => norm_nonneg _) (rf_acc_int hζ hε h i ha (hx.1.trans hx.2) hb)
  rcases le_total u u' with h1 | h1
  · rw [norm_sub_rev]; exact key u u' hu hu' h1
  · exact key u' u hu' hu h1

/-- The closed cell of a witness in the central part lies within `hτ0/16` of it and inside `[0,T]`. -/
lemma rf_cell_sub {P : rf_Par} (hP : rf_ParOK P) {T h t : ℝ} (h0 : 0 < h) (hJ : h ≤ P.J) {q : ℤ}
    (ht : t ∈ rf_cell P.τ0 h q) (hc : t ∈ rf_central P T) :
    Icc (q * (h * P.τ0 / 16)) ((q + 1) * (h * P.τ0 / 16)) ⊆ Icc (t - h * P.τ0 / 16) (t + h * P.τ0 / 16) ∧
      0 ≤ q * (h * P.τ0 / 16) ∧ (q + 1) * (h * P.τ0 / 16) ≤ T := by
  have hτ0 : 0 < P.τ0 := div_pos hP.ε_pos hP.W_pos
  have e : (q + 1 : ℝ) * (h * P.τ0 / 16) = q * (h * P.τ0 / 16) + h * P.τ0 / 16 := by ring
  have ht1 := ht.1
  have ht2 := ht.2
  have hhJ : h * P.τ0 ≤ P.J * P.τ0 := mul_le_mul_of_nonneg_right hJ hτ0.le
  have hhτ : 0 < h * P.τ0 := mul_pos h0 hτ0
  have hc1 : 3 * P.J * P.τ0 ≤ t := hc.1
  have hc2 : t ≤ T - 3 * P.J * P.τ0 := hc.2
  have e3 : 3 * P.J * P.τ0 = 3 * (P.J * P.τ0) := by ring
  refine ⟨Icc_subset_Icc (by linarith) (by linarith), by linarith, by linarith⟩

end ChaosF.Proofs
