module

public import ChaosF.Section7.Proofs.ArrWeightedDepth
public import ChaosF.Section6.Proofs.CurrentHatWeightedExpected
public import ChaosF.Section7.Proofs.ArrWeightedSup

/-! # Uniform expectation bound for the maximal impulse of one receiver -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal

theorem current_hat_weighted_receiver (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cμ : ℝ) (hCμ : 0<Cμ) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, 2 ≤ N → ∀ s a b h d : ℝ,
        0 ≤ a → a ≤ b → b ≤ T → b-a ≤ h → s ∈ Icc a b →
        charge N ≤ h → h ≤ 1 → charge N ≤ d → d ≤ 1 →
        ∀ x : ℝ → Pos, Continuous x → ∀ J : Finset (Fin N),
        ∀ (μ : Measure Phase) [IsProbabilityMeasure μ],
        μ≤ENNReal.ofReal Cμ • RepulsiveChaos.markLaw E.f s→
        let g := fun u (z : Phase) => charge N •
          outForce χ E.ζ (E.ε N) d (x u - (E.φ u s z).1)
        let F := fun Z => sSup ((fun t => ‖arr_weighted_Z μ J g a t Z‖) '' Icc a b)
        Measurable F ∧ (∃ M, ∀ Z, |F Z| ≤ M) ∧
          (∫ Z, F Z ∂(Measure.pi fun _ : Fin N=>μ)) ≤ C * logScale N ^ 3 * Real.sqrt (charge N * h) := by
  obtain ⟨A,hA,hexpected⟩ := current_hat_weighted_expected T pad Cf cf Cμ hCμ
  obtain ⟨C,hC,hdepth⟩ := arr_weighted_depth A hA
  refine ⟨C,hC,?_⟩
  intro E hE hT N hN s a b h d ha hab hb hlen hs hqh hh hqd hd₁ x hx J μ hprob hμ g F
  subst T
  have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hn _
  have hq : 0 < charge N := inv_pos.mpr hn
  have hd : 0 < d := hq.trans_le hqd
  have hpad : Icc a b ⊆ paddedWindow E.T pad := by
    intro u hu
    have hp := hE.data.toRepulsive.pad_pos
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have ha' := hpad (left_mem_Icc.mpr hab)
  have hb' := hpad (right_mem_Icc.mpr hab)
  have hs' := hpad hs
  obtain ⟨g',hgm,hcap,hagree⟩ :=
    arr_weighted_source_clamped hE.flow hχ hE.cut hε hd hq.le hs' ha' hb' hab x hx
  let M := charge N * (16/d^2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hpt (u : ℝ) (hu : u ∈ Icc a b) (z : Phase) : g' u z = g u z :=
    hagree u hu z
  have heq (t : ℝ) (ht : t ∈ Icc a b) (Z : Config N) :
      arr_weighted_Z μ J g' a t Z = arr_weighted_Z μ J g a t Z := by
    unfold arr_weighted_Z
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    simp_rw [hpt u ⟨hu.1,hu.2.trans ht.2⟩]
  have hsup (Z : Config N) : F Z =
      sSup ((fun t => ‖arr_weighted_Z μ J g' a t Z‖) '' Icc a b) := by
    change sSup ((fun t => ‖arr_weighted_Z μ J g a t Z‖) '' Icc a b) = _
    rw [Set.image_congr (fun t ht => congrArg norm (heq t ht Z).symm)]
  obtain ⟨hFm,hFbdd⟩ := arr_weighted_sup μ J g' hgm hab hM (fun t _ => hcap t)
  have hF₀ (Z : Config N) : 0 ≤ F Z := by
    rw [hsup Z]
    exact (norm_nonneg _).trans (le_csSup (hFbdd Z)
      (mem_image_of_mem _ (left_mem_Icc.mpr hab)))
  refine ⟨?_,?_,?_⟩
  · have he : F = fun Z => sSup ((fun t => ‖arr_weighted_Z μ J g' a t Z‖) '' Icc a b) :=
      funext hsup
    rw [he]
    exact hFm
  · obtain ⟨_, hinc⟩ := arr_weighted_increments μ J g' hgm hab hM (fun t _ => hcap t)
    refine ⟨(2*N*M)*(b-a), fun Z => ?_⟩
    rw [abs_of_nonneg (hF₀ Z), hsup Z]
    refine csSup_le ((nonempty_Icc.mpr hab).image _) ?_
    rintro _ ⟨t,ht,rfl⟩
    have hstep := (hinc a (left_mem_Icc.mpr hab) t ht).1 Z
    have hzero : arr_weighted_Z μ J g' a a Z = 0 := by simp [arr_weighted_Z]
    have hu : ‖arr_weighted_Z μ J g' a t Z‖ ≤ (2*N*M)*(t-a) := by
      simpa only [hzero,sub_zero] using hstep
    exact hu.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) (by positivity))
  · obtain ⟨k,hk⟩ := hdepth N hN
    obtain ⟨G,hGi,hG,hmean⟩ := hexpected hχ hE.cut hE.data hE.flow
      hε hd hd₁ hq.le hs' ha' hb' hab (hlen.trans hh) x hx N J k μ hμ
    have hFG (Z : Config N) : F Z ≤ G Z := by
      change sSup ((fun t => ‖arr_weighted_Z μ J g a t Z‖) '' Icc a b) ≤ _
      refine csSup_le ((nonempty_Icc.mpr hab).image _) ?_
      rintro _ ⟨t,ht,rfl⟩
      exact hG Z t ht
    exact (integral_mono_of_nonneg (Filter.Eventually.of_forall hF₀) hGi
      (Filter.Eventually.of_forall hFG)).trans
        (hmean.trans (hk d h (b-a) hqd hd₁ hqh hh (sub_nonneg.mpr hab) hlen))

end ChaosF.Proofs
