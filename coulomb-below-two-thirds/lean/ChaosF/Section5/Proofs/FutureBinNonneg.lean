module
public import ChaosF.Section5.Proofs.FutureActualBinCover

@[expose] public section
namespace ChaosF.Proofs

theorem future_bin_first_nonneg {E : Env} {N K : ℕ} (hN : 2≤N) (t₀ r : ℝ)
    (p : FutureBinIdx K) (q : FutureQuad N) (w : Config N) : 0≤futureBinFirst E N K t₀ r p q w := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have ha : 0≤S4.aStep N := zero_le_one.trans (future_aStep_lower N hN).1
  unfold futureBinFirst
  dsimp only
  apply mul_nonneg (by unfold futureBinU futureBinY; positivity)
  unfold futureInternalFirst
  split
  · split
    · exact (future_joint_same_kernel_bounds E _ _ _ _ _ _ _ _).1
    · apply mul_nonneg
      · unfold futureVisitMask
        split
        · unfold futureOneKernel; split <;> (try split) <;> norm_num
        · norm_num
      · unfold futureOneKernel; split <;> (try split) <;> norm_num
  · norm_num

theorem future_bin_wedge_nonneg {E : Env} {N K : ℕ} (hN : 2≤N) (t₀ r : ℝ)
    (p : FutureBinIdx K) (q : FutureQuad N) (w : Config N) : 0≤futureBinWedge E N K t₀ r p q w := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  obtain ⟨hh,_,_,_,_,_,_,_,_,_,_,_,_⟩ := future_step_scales N hN
  unfold futureBinWedge
  dsimp only
  apply mul_nonneg (by unfold futureBinU futureBinY; positivity)
  unfold futureInternalWedge
  dsimp only
  split
  · split
    · apply mul_nonneg (future_joint_same_kernel_bounds E _ _ _ _ _ _ _ _).1
      unfold futureOneKernel; split <;> (try split) <;> norm_num
    · split
      · apply mul_nonneg (future_joint_kernel_bounds E _ _ _ _ _ _ _ _ _ _).1
        unfold futureOneKernel; split <;> (try split) <;> norm_num
      · apply mul_nonneg
        · apply mul_nonneg
          · unfold futureVisitMask
            split
            · unfold futureOneKernel; split <;> (try split) <;> norm_num
            · norm_num
          · unfold futureOneKernel; split <;> (try split) <;> norm_num
        · unfold futureOneKernel; split <;> (try split) <;> norm_num
  · norm_num
end ChaosF.Proofs
