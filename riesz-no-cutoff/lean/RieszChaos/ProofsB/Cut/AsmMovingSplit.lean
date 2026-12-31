module

public import RieszChaos.ProofsB.Cut.AsmTaperJet
public import RieszChaos.ProofsB.Cut.AsmRawJet

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

noncomputable def cut_asm_reference (D : CutTrial) {N : ℕ} (s : ℝ) (Z : Config N) : Config N :=
  fun k => (velocity (Z k),rieszField D.α D.g s (position (Z k)))

noncomputable def cut_asm_delta (D : CutTrial) {N : ℕ} (s : ℝ) (Z : Config N) : Config N :=
  fun k => (0,S10.newtonAccel D.α N Z k - rieszField D.α D.g s (position (Z k)))

theorem cut_asm_field_split (D : CutTrial) {N : ℕ} (s : ℝ) (Z : Config N) :
    RieszChaos.rieszParticleField D.α Z = cut_asm_reference D s Z + cut_asm_delta D s Z := by
  funext k
  change (configVelocity Z k,RieszChaos.rieszAcceleration D.α Z k) =
    (velocity (Z k) + 0,rieszField D.α D.g s (position (Z k)) +
      (S10.newtonAccel D.α N Z k - rieszField D.α D.g s (position (Z k))))
  rw [add_zero,add_sub_cancel]
  unfold RieszChaos.rieszAcceleration S10.newtonAccel
  rw [one_div]
  rfl

noncomputable def cut_asm_visit_jet (D : CutTrial) (n : ℕ) {N : ℕ}
    (s : ℝ) (i j : Fin N) (u : ℝ) (Z : Config N) : ℝ :=
  (deriv (cut_asm_eta_smooth D N) u * cutSwitch D.χ D.row i j Z -
    cutEta D.χ D.row N u * fderiv ℝ (cutSwitch D.χ D.row i j) Z
      (cut_asm_reference D s Z)) * cut_raw D n N s i j u Z

noncomputable def cut_asm_switch_jet (D : CutTrial) (n : ℕ) {N : ℕ}
    (s : ℝ) (i j : Fin N) (u : ℝ) (Z : Config N) : ℝ :=
  cutEta D.χ D.row N u * cut_raw D n N s i j u Z *
    fderiv ℝ (cutSwitch D.χ D.row i j) Z (cut_asm_delta D s Z)

noncomputable def cut_asm_transport_jet (D : CutTrial) (n : ℕ) {N : ℕ}
    (s : ℝ) (i j : Fin N) (u : ℝ) (Z : Config N) : ℝ :=
  (1-cutEta D.χ D.row N u*cutSwitch D.χ D.row i j Z) *
    cut_LT D.flow (D.a N) D.χ D.row n s i j u Z

set_option maxHeartbeats 650000 in
/-- The moving derivative splits into the averaged gated prediction,
the transport cost, the Newton switch error, and reference visit terms. -/
theorem cut_asm_moving_split (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) {i j : Fin N} (hij : i ≠ j)
    (u : ℝ) (hu : u ∈ Icc 0 (signH D.row N)) (Z : Config N) :
    let h := signH D.row N
    fderiv ℝ (cut_moving_taper D n N i j (s+u)) (s,Z)
      (1,RieszChaos.rieszParticleField D.α Z) =
    (1/h) * cutL D.χ D.row (cut_raw D n N) s i j u Z +
      (1-u/h)*(cut_asm_transport_jet D n s i j u Z -
        cut_asm_switch_jet D n s i j u Z + cut_asm_visit_jet D n s i j u Z) := by
  intro h
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  have hsu : s+u ∈ profileTimeInterval D.T :=
    ⟨add_nonneg hs.1 hu.1,by linarith [hs.2,hu.2,signH_le_one D.hrow hN]⟩
  rw [cut_asm_taper_jet D hf n hN ha s u hu.1 i j Z,
    cut_asm_moving_raw_jet D hf n hN ha s u hs' hsu hij Z,
    cut_asm_field_split D s Z,map_add]
  unfold cutL cut_asm_transport_jet cut_asm_switch_jet cut_asm_visit_jet
  ring

end RieszChaos.ProofsB
