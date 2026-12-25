module
public import ChaosF.Section7.Proofs.PincFullFlowJets
public import ChaosF.Section7.Proofs.PincTimeBound
public import ChaosF.Section7.Proofs.PincGenericJets

@[expose] public section
namespace ChaosF.S7
open Set S6 RepulsiveChaos ChaosF.Proofs
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

/-- Actual velocity of the difference of the two suffix trajectories. -/
noncomputable def pincVelocity {F : Pred} {N : ℕ} (L : Restart N) (z w : Phase)
    (u : ℝ) (x : Pos) : Pos :=
  let zb := F.E.φ L.I.b L.I.a (x,z.2)
  (F.E.φ u L.I.b (zb+(L.I.h • w.1,w.2))).2-(F.E.φ u L.I.b zb).2

/-- Uniform unscaled position jets of the velocity difference.
No smallness assumption on the fixed phase increment w. -/
theorem pinc_velocity_jets (Cf pad : ℝ) (hCf : 0≤Cf) (hp : 0<pad) :
    ∃ K : ℝ, 0<K ∧ ∀ {F : Pred} {N : ℕ} (L : Restart N) (P : Prof)
      (Bs : ℕ→ℝ) (T cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N)
      (hL : L.Ok F Λ) (ho : L.Outer) (hτ : scTau N≤min 1 (pad/2))
      (z w : Phase) (u : ℝ) (hu : u∈Icc L.I.b L.T'),
      ContDiff ℝ 2 (pincVelocity (F:=F) L z w u) ∧
      ∀ x,∀ j≤(2:ℕ),‖iteratedFDeriv ℝ j (pincVelocity (F:=F) L z w u) x‖≤K*‖w‖ := by
  let v := min 1 (pad/2)
  have hv : 0<v := lt_min (by norm_num) (by positivity)
  have hv1 : v≤1 := min_le_left _ _
  obtain ⟨C,hC,hFlow⟩ := pinc_full_flow_jets Cf v hCf hv hv1
  let K := 2*(max 1 C+1)^3
  refine ⟨K,by unfold K; positivity,?_⟩
  intro F N L P Bs T cf Λ hF hL ho hτ z w u hu
  let a := L.I.a
  let b := L.I.b
  have ha : a∈Icc 0 F.E.T := ⟨hF.ok.start.trans hL.start,hL.order.trans (hL.suffix.trans (hL.stop.trans hF.ok.stop))⟩
  have hb : b∈Icc 0 F.E.T := ⟨ha.1.trans hL.order,hL.suffix.trans (hL.stop.trans hF.ok.stop)⟩
  have hw (s : ℝ) (hs : s∈Icc 0 F.E.T) :
      s∈paddedWindow F.E.T pad ∧ ∀ σ∈Icc (0:ℝ) 1,s+v*σ∈Icc (-pad/2) (F.E.T+pad/2) := by
    refine ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,?_⟩
    intro σ hσ
    have h₁ : 0≤v*σ := mul_nonneg hv.le hσ.1
    have h₂ : v*σ≤pad/2 := (mul_le_of_le_one_right hv.le hσ.2).trans (min_le_right _ _)
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hlen := hL.suffix_len
  rw [ho.2.2.1] at hlen
  have hab : b-a∈Icc (0:ℝ) v := ⟨sub_nonneg.mpr hL.order,(show b-a≤scTau N by dsimp [a,b]; linarith [hL.suffix]).trans hτ⟩
  have hbu : u-b∈Icc (0:ℝ) v := ⟨sub_nonneg.mpr hu.1,(show u-b≤scTau N by dsimp [b]; linarith [hL.order,hu.2]).trans hτ⟩
  obtain ⟨hΦ,hΦb⟩ := hFlow hF.env.data hF.env.flow a (hw a ha).1 (hw a ha).2 (b-a) hab
  obtain ⟨hΨ,hΨb⟩ := hFlow hF.env.data hF.env.flow b (hw b hb).1 (hw b hb).2 (u-b) hbu
  rw [show a+(b-a)=b by ring] at hΦ hΦb
  rw [show b+(u-b)=u by ring] at hΨ hΨb
  let d : Phase := (L.I.h • w.1,w.2)
  have hh : 0≤L.I.h ∧ L.I.h≤1 := by
    rw [ho.1]
    refine ⟨by unfold sch1 powScale; positivity,?_⟩
    have H : sch1 N≤scTau N := by
      unfold sch1 scTau powScale
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤N by have := hF.two; omega)) (by norm_num [eta])
    exact H.trans (hτ.trans hv1)
  have hd : ‖d‖≤‖w‖ := by
    unfold d
    rw [Prod.norm_def,norm_smul,Real.norm_of_nonneg hh.1]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) hh.2).trans (norm_fst_le w)) (norm_snd_le w)
  exact pinc_velocity_composition_jets C hC (F.E.φ b a) (F.E.φ u b) hΦ hΨ hΦb hΨb z d w hd

end ChaosF.S7
