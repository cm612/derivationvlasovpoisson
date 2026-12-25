module

public import ChaosF.Section9.Proofs.LngCShell

/-! Measurable pieces of the shell impulse obtained by filtering its sources. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open S3 (Block Entries sc ref)
open S9
open scoped BigOperators

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- The shell force contributed by the sources with property `Q` at time `u`. -/
noncomputable def lngC_shell_piece (D : Block N) (H : Entries N) (U : ℝ)
    (Q : ℝ → Fin N → Prop) (i : Fin N) (u : ℝ) : ℝ :=
  ∑ l ∈ (cur D H u).filter (fun l => lngC_ShellContact D U u l i ∧ Q u l), D.F u l i

private lemma lngC_shell_piece_force_nonneg (D : Block N) (u : ℝ) (l i : Fin N) : 0 ≤ D.F u l i := by
  unfold Block.F Sparse.pairF
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (norm_nonneg _)

lemma lngC_shell_piece_integrable (D : Block N) (hD : Physical D T pad f) (hN : 2 ≤ N)
    (hpad : 0 < pad) (hend : D.t₀ + D.tf < T + pad) (H : Entries N) (U : ℝ)
    (Q : ℝ → Fin N → Prop) (hQ : ∀ l, MeasurableSet {u | Q u l})
    (i : Fin N) {t : ℝ} (ht : t ∈ Icc 0 D.tf) :
    IntegrableOn (lngC_shell_piece D H U Q i) (Ioc 0 t) := by
  have h₀ : D.t₀ ∈ paddedWindow T pad :=
    ⟨by linarith [hD.start.1], by linarith [hD.start.2]⟩
  have hbar : ContinuousOn (fun u => (D.bar u i).2) (Icc 0 D.tf) := by
    intro u hu
    have huw : D.t₀ + u ∈ paddedWindow T pad :=
      ⟨by linarith [hD.start.1, hu.1], by linarith [hu.2]⟩
    have hder := (hD.flow.deriv D.t₀ h₀ (D.t₀ + u) huw (D.γ 0 i)).comp_const_add D.t₀ u
    exact hder.continuousAt.continuousWithinAt.snd
  have hmeas (l : Fin N) : MeasurableSet (Icc 0 D.tf ∩
      {u | l ∈ cur D H u ∧ lngC_ShellContact D U u l i ∧ Q u l}) := by
    have hr := (lngA_closed_r D hD l i (sc xb N)).measurableSet
    have hv := ((lngA_phys_vel D hD l).sub hbar).norm
    have hlo : MeasurableSet (Icc 0 D.tf ∩ {u | U / 2 ≤ ‖(D.γ u l).2 - (D.bar u i).2‖}) :=
      (hv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).measurableSet
    have hhi : MeasurableSet (Icc 0 D.tf ∩ {u | ‖(D.γ u l).2 - (D.bar u i).2‖ ≤ 2 * U}) :=
      (hv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).measurableSet
    convert (lngC_cur_meas D H l).inter (hr.inter (hlo.inter (hhi.inter (hQ l)))) using 1
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, lngC_ShellContact]
    tauto
  have hint := integrableOn_filter_sum (fun u l => D.F u l i)
    (fun u l => l ∈ cur D H u ∧ lngC_ShellContact D U u l i ∧ Q u l)
    (fun l => lngA_phys_F D hD hN l i) hmeas
  have hsub : Ioc (0 : ℝ) t ⊆ Icc 0 D.tf := fun _ hu => ⟨hu.1.le, hu.2.trans ht.2⟩
  refine (hint.mono_set hsub).congr_fun ?_ measurableSet_Ioc
  intro u _
  unfold lngC_shell_piece
  apply Finset.sum_congr
  · ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · intros
    rfl

lemma lngC_shell_piece_nonneg (D : Block N) (H : Entries N) (U : ℝ)
    (Q : ℝ → Fin N → Prop) (i : Fin N) (u : ℝ) : 0 ≤ lngC_shell_piece D H U Q i u :=
  Finset.sum_nonneg fun l _ => lngC_shell_piece_force_nonneg D u l i

lemma lngC_shell_piece_contact (D : Block N) (H : Entries N) (U : ℝ)
    (Q : ℝ → Fin N → Prop) (i : Fin N) (u : ℝ) (h : 0 < lngC_shell_piece D H U Q i u) :
    ∃ l ∈ cur D H u, lngC_ShellContact D U u l i ∧ Q u l ∧ 0 < D.F u l i := by
  by_contra! hnone
  have hle : lngC_shell_piece D H U Q i u ≤ 0 := by
    unfold lngC_shell_piece
    refine Finset.sum_nonpos fun l hl => ?_
    obtain ⟨hcur, hcontact, hQ⟩ := Finset.mem_filter.1 hl
    exact hnone l hcur hcontact hQ
  exact (not_lt_of_ge hle) h

/-- If every contributing source belongs to a piece, the sum of the pieces bounds the shell force. -/
lemma lngC_shell_piece_cover {ι : Type} [Fintype ι] (D : Block N) (H : Entries N) (U : ℝ)
    (Q : ι → ℝ → Fin N → Prop) (i : Fin N) (u : ℝ)
    (hc : ∀ l ∈ cur D H u, lngC_ShellContact D U u l i → ∃ e, Q e u l) :
    lngC_shell D H U i u ≤ ∑ e, lngC_shell_piece D H U (Q e) i u := by
  simp only [lngC_shell, lngC_shell_piece, Finset.sum_filter]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  refine Finset.sum_le_sum fun l hl => ?_
  have hn (e : ι) (he : e ∈ (Finset.univ : Finset ι)) :
      0 ≤ if lngC_ShellContact D U u l i ∧ Q e u l then D.F u l i else 0 := by
    split_ifs
    · exact lngC_shell_piece_force_nonneg D u l i
    · exact le_rfl
  by_cases h : lngC_ShellContact D U u l i
  · obtain ⟨e, he⟩ := hc l hl h
    have hb := Finset.single_le_sum (f := fun e =>
      if lngC_ShellContact D U u l i ∧ Q e u l then D.F u l i else 0) hn (Finset.mem_univ e)
    simpa only [h, he, true_and, if_true] using hb
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg hn

end ChaosF.Proofs
