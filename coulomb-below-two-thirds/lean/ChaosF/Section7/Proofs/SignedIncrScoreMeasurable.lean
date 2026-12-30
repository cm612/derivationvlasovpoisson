module

public import ChaosF.Section7.Proofs.VelBridge
public import ChaosF.Section6.Proofs.XvalMeas
public import ChaosF.Gen.EnvVel

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- The true switched score at a fixed time is measurable in the
array. This allows an arbitrary measurable offset probe. -/
theorem signed_incr_coef_measurable_at {F : Pred} {N : ℕ} (s : ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) (i j : Fin N) (t : ℝ) (ht : t∈Icc s F.θ) :
    Measurable (fun Z : Config N => F.coef s Z i j t) := by
  have ht' : t∈Icc 0 F.E.T := ⟨h.ok.start.trans (h.mem.1.trans ht.1),ht.2.trans h.ok.stop⟩
  have hp := h.env.data.pad_pos
  have hwin : t∈paddedWindow F.E.T pad := ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
  have hS : Continuous (F.E.s t) :=
    (h.env.vel.cont).comp_continuous
      (continuous_const.prodMk continuous_id) (fun z => ⟨hwin,mem_univ z⟩)
  have hpath (k : Fin N) : Measurable (fun Z : Config N => F.path s Z k t) := by
    have hh := (xv_path_meas s k P Bs T pad Cf cf h).comp
      (measurable_id.prodMk (measurable_const : Measurable (fun _ : Config N => t)))
    have he : (fun Z : Config N => F.path s Z k t) =
        fun Z => xvPath (F := F) s k (Z,t) := by
      funext Z
      exact (xv_path_eq s k (Z,t) ht').symm
    rw [he]
    exact hh
  simp only [F.coef_eq_vel]
  exact (hP.ω.1.continuous.measurable.comp ((xv_speed_meas s i j P Bs T pad Cf cf h).norm.div_const _)).smul
    ((hS.measurable.comp (hpath i)).sub (hS.measurable.comp (hpath j)))

end ChaosF.S7
