module

public import ChaosF.Section7.Proofs.ArrRepeatDefs
public import ChaosF.Section7.Proofs.ArrTubeSetup
public import ChaosF.Section7.Proofs.ArrProbeWindow

/-! # Extending the time interval for the two occupations -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7

theorem arr_rep_time {N : ℕ} (hn : 2 ≤ N) {F : Pred} {L : Restart N} {A : ℝ}
    (h : L.Ok F A) : 0 < L.I.h ∧ L.I.h ≤ scTau N := by
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  rcases h.level with he|he
  · rw [he.1]
    exact ⟨Real.rpow_pos_of_pos (by linarith) _,
      Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])⟩
  rw [he.1]
  exact ⟨Real.rpow_pos_of_pos (by linarith) _,
    Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])⟩

theorem arr_rep_setup {N : ℕ} {F : Pred} {L : Restart N} {b : Bool} {pad Cf cf A : ℝ}
    (h : arr_WindowSetup F (L.I.from' b) N pad Cf cf) (hok : L.Ok F A)
    (hp : scTau N < pad) : arr_RepSetup F L b pad Cf cf := by
  have hn : 2 ≤ N := by have := h.pop; omega
  obtain ⟨hh,ht⟩ := arr_rep_time hn hok
  have hc := h.env.data.C_pos
  have hτ := hh.trans_le ht
  have hθ := hok.suffix.trans hok.stop
  have hαθ := h.time.1.trans h.time.2
  have hwin : Icc F.α (F.θ+scTau N) ⊆ paddedWindow F.E.T pad := by
    intro t hmem
    exact ⟨by linarith only [h.start,hmem.1,hτ,hp], by linarith only [h.stop,hmem.2,hp]⟩
  refine ⟨h.env,hwin ⟨h.time.1,h.time.2.trans (le_add_of_nonneg_right hτ.le)⟩,hok.start,
    hok.order,hok.len,add_le_add hθ ht,hwin,?_,hh⟩
  have he : (1+Cf)*scTau N ≤ 1/2 := h.small
  calc
    _ ≤ Cf*(2*scTau N)^2 := by gcongr <;> linarith [h.length]
    _ ≤ ((1+Cf)*scTau N)^2 := by linarith only [sq_nonneg ((Cf-1)*scTau N)]
    _ ≤ (1/2:ℝ)^2 := by gcongr
    _ = _ := by norm_num

end ChaosF.Proofs
