module

public import ChaosF.Final.Proofs.TagCore

/-! # Part F, flux correction (F5, step B): the Newton flow commutes with translations of all positions.

`flx_transl y Z` translates every position of `Z` by `y` (velocities unchanged). The proof is that of `fin_flow_perm`
(`FinDens.lean`) with the relabelling replaced by the translation: the translated entire solution is an entire solution from
the translated datum, the force is translation invariant, and the entire solution is unique (`bf_flow_general`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter
open scoped ENNReal

/-- Translation of all particle positions by `y` (velocities unchanged). -/
def flx_transl {N : ℕ} (y : Pos) (Z : Config N) : Config N :=
  fun i => ((Z i).1 + y, (Z i).2)

/-- The particle force is invariant under translation of the configuration (it depends on differences of positions). -/
theorem flx_particleForce_transl {N : ℕ} (Kε : Pos → Pos) (y : Pos) (Z : Config N) (i : Fin N) :
    CoulombCutoff.particleForce Kε (flx_transl y Z) i = CoulombCutoff.particleForce Kε Z i := by
  unfold CoulombCutoff.particleForce flx_transl
  simp only [add_sub_add_right_eq_sub]

/-- The translated entire solution is an entire solution from the translated datum. -/
theorem flx_entire_transl {K : Pos → Pos} {N : ℕ} (y : Pos) {Z : Config N} {γ : ℝ → Config N}
    (hγ : General.IsEntire K Z γ) :
    General.IsEntire K (flx_transl y Z) (fun t => flx_transl y (γ t)) := by
  obtain ⟨h0, hd, hder⟩ := hγ
  refine ⟨?_, ?_, ?_⟩
  · simp only [h0]
  · intro t i j hij h
    simp only [flx_transl] at h
    exact hd t i j hij (add_right_cancel h)
  · intro t
    rw [hasDerivAt_pi]
    intro i
    have hi := (hasDerivAt_pi.1 (hder t)) i
    have hd' := (hi.fst.add_const y).prodMk hi.snd
    convert hd' using 1
    simp only [CoulombCutoff.particleField, flx_transl, flx_particleForce_transl]
    rfl

/-- Translation invariance of the good set. -/
theorem flx_good_transl {K : Pos → Pos} {N : ℕ} (y : Pos) {Z : Config N}
    (hZ : Z ∈ General.goodInitial K) : flx_transl y Z ∈ General.goodInitial K := by
  obtain ⟨γ, hγ⟩ := hZ
  exact ⟨_, flx_entire_transl y hγ⟩

/-- The flow commutes with translations, for a force of the class `General.FlowKernel`. -/
theorem flx_flow_transl {K : Pos → Pos} (hK : General.FlowKernel K) {N : ℕ} (hN : 1 ≤ N)
    (y : Pos) (t : ℝ) (Z : Config N) :
    General.flow K t (flx_transl y Z) = flx_transl y (General.flow K t Z) := by
  classical
  by_cases hZ : Z ∈ General.goodInitial K
  · have hZ' := flx_good_transl (K := K) y hZ
    have hu := (ChaosF.BarrierProofs.bf_flow_general K hK N hN).2.2.1
    have hγ : General.IsEntire K (flx_transl y Z)
        (fun s => flx_transl y (General.flow K s Z)) :=
      flx_entire_transl y (ChaosF.BarrierProofs.bf_chosen_entire hZ)
    have h := (hu _ hZ').unique (ChaosF.BarrierProofs.bf_chosen_entire hZ') hγ
    exact congrFun h t
  · have hZ' : flx_transl y Z ∉ General.goodInitial K := by
      intro h
      apply hZ
      have h2 := flx_good_transl (K := K) (-y) h
      convert h2 using 1
      funext i
      simp [flx_transl]
    simp [General.flow, hZ, hZ']

/-- The Newton flow commutes with translations of all positions (`particleFlow` is the flow of the core force). -/
theorem flx_particleFlow_transl (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (y : Pos) (t : ℝ) (Z : Config N) :
    particleFlow ζ β t (flx_transl y Z) = flx_transl y (particleFlow ζ β t Z) := by
  have hr : 0 < coreRadius β N := by
    unfold coreRadius; exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  exact flx_flow_transl (tag_flowKernel ζ hζ hr) hN y t Z

end ChaosF.Proofs
