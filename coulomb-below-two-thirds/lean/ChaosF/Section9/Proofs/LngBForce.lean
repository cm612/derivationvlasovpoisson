module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.Proofs.LngBStops
public import ChaosF.Section3.Proofs.MeetProb
public import ChaosF.Section2.Proofs.ExtKernel

/-! # Separating the near impulse from the signed far error -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 MeasureTheory Set Classical

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

lemma lngB_force_split (D : Block N) (u : ℝ) (j : Fin N) (Z W : Pos) :
    ‖charge N • ∑ i ∈ Finset.univ.erase j, coreForce D.ζ D.ε ((D.γ u j).1 - (D.γ u i).1) - W‖ ≤
    (∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ D.r u j i ≤ sc xb N), D.F u j i) +
    ‖charge N • ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ sc xb N < D.r u i j),
      coreForce D.ζ D.ε ((D.γ u j).1 - (D.γ u i).1) - Z‖ + ‖Z - W‖ := by
  let K := fun i => coreForce D.ζ D.ε ((D.γ u j).1 - (D.γ u i).1)
  let S := Finset.univ.erase j
  let A := Finset.univ.filter (fun i => i ≠ j ∧ D.r u j i ≤ sc xb N)
  let B := Finset.univ.filter (fun i => i ≠ j ∧ sc xb N < D.r u i j)
  have he : ∑ i ∈ S, K i = (∑ i ∈ A, K i) + ∑ i ∈ B, K i := by
    have h := Finset.sum_filter_add_sum_filter_not S (fun i => D.r u j i ≤ sc xb N) K
    have ha : S.filter (fun i => D.r u j i ≤ sc xb N) = A := by ext; simp [S,A]
    have hb : S.filter (fun i => ¬ D.r u j i ≤ sc xb N) = B := by
      ext i
      have hs : i ∈ S ↔ i ≠ j := by simp [S]
      constructor
      · intro hmem
        obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hmem
        have hlt := lt_of_not_ge hd
        rw [Block.r, norm_sub_rev] at hlt
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.mp hi, hlt⟩
      · intro hmem
        obtain ⟨_, hi, hlt⟩ := Finset.mem_filter.mp hmem
        rw [Block.r, norm_sub_rev] at hlt
        exact Finset.mem_filter.mpr ⟨hs.mpr hi, not_le.mpr hlt⟩
    rw [ha, hb] at h
    exact h.symm
  have h₀ : charge N • ∑ i ∈ S, K i - W =
      charge N • ∑ i ∈ A, K i + (charge N • ∑ i ∈ B, K i - Z) + (Z - W) := by
    rw [he, smul_add]
    abel
  rw [h₀]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [Finset.smul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (by unfold charge; positivity)]
  exact le_rfl

lemma lngB_force_cont (D : Block N) (hD : Physical D T pad f) (hN : 2 ≤ N)
    (i j : Fin N) (hne : i ≠ j) :
    ContinuousOn (fun u => coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u j).1)) (Icc 0 D.tf) := by
  intro u hu
  have hne' := sub_ne_zero.mpr (lngA_phys_dist D hD u hu i j hne)
  exact (coreForce_contAt hD.cut.smooth.continuousOn (block_eps_pos D hN) hne').comp_continuousWithinAt (f := fun v => (D.γ v i).1 - (D.γ v j).1)
    ((lngA_phys_gamma D hD i u hu).sub (lngA_phys_gamma D hD j u hu))

lemma lngB_field_cont (D : Block N) (hD : Physical D T pad f)
    (hf : BaseData T pad Cf cf f) (hpad : D.tf < pad)
    (X : ℝ → Pos) (hX : ContinuousOn X (Icc 0 D.tf)) :
    ContinuousOn (fun u => E f (D.t₀ + u) (X u)) (Icc 0 D.tf) := by
  let k (u : ℝ) := D.t₀ + max 0 (min u D.tf)
  have hk : Continuous k := by unfold k; fun_prop
  have hki (u : ℝ) : k u ∈ paddedWindow T pad := by
    unfold k
    have h₁ := le_max_left (0:ℝ) (min u D.tf)
    have h₂ := max_le hD.range.1 (min_le_right u D.tf)
    exact ⟨by linarith [hD.start.1, hf.pad_pos], by linarith [hD.start.2]⟩
  have h := dns_reference_clamped_field hf k hk hki
  refine (h.comp_continuousOn (continuousOn_id.prodMk hX)).congr ?_
  intro u hu
  simp only [Function.comp_apply, id, k, min_eq_left hu.2, max_eq_right hu.1]

end ChaosF.Proofs
