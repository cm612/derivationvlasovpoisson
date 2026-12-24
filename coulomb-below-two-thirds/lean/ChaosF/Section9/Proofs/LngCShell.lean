module

public import ChaosF.Section9.Proofs.LngAClosed

/-! The shell impulse as a nonnegative integral supported on actual contacts. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 MeasureTheory Set Classical
open scoped BigOperators

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

lemma lngC_cur_meas (D : Block N) (H : Entries N) (l : Fin N) :
    MeasurableSet {u | l ∈ cur D H u} := by
  have heq : {u | l ∈ cur D H u} =
      {_u | l ∈ D.O} ∪ ⋃ n : ℕ, ({_u | n < H.len ∧ l ∈ grp D (H.rep n)} ∩ Ici (H.time n)) := by
    ext u
    simp only [S9.cur, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
      mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff, mem_Ici]
    constructor
    · rintro (h | ⟨n, ⟨hn, hu⟩, hl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨n, ⟨hn, hl⟩, hu⟩
    · rintro (h | ⟨n, ⟨hn, hl⟩, hu⟩)
      · exact Or.inl h
      · exact Or.inr ⟨n, ⟨hn, hu⟩, hl⟩
  rw [heq]
  exact (MeasurableSet.const _).union
    (MeasurableSet.iUnion fun _ => (MeasurableSet.const _).inter measurableSet_Ici)

/-- The fixed-radius contact in the shell, with velocity measured relative to the target reference. -/
def lngC_ShellContact (D : Block N) (U u : ℝ) (l i : Fin N) : Prop :=
  D.r u l i ≤ sc xb N ∧ U / 2 ≤ ‖(D.γ u l).2 - (D.bar u i).2‖ ∧
    ‖(D.γ u l).2 - (D.bar u i).2‖ ≤ 2 * U

/-- The integrand of `S9.shellB`. -/
noncomputable def lngC_shell (D : Block N) (H : Entries N) (U : ℝ) (i : Fin N) (u : ℝ) : ℝ :=
  ∑ l ∈ (cur D H u).filter (fun l => lngC_ShellContact D U u l i), D.F u l i

lemma lngC_shell_eq (D : Block N) (H : Entries N) (U t₁ t₂ : ℝ) (i : Fin N) :
    shellB D H U t₁ t₂ i = ∫ u in t₁..t₂, lngC_shell D H U i u := by
  unfold shellB lngC_shell
  apply intervalIntegral.integral_congr
  intro u _
  apply Finset.sum_congr
  · ext l
    constructor
    · intro h
      obtain ⟨hm, hc⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hm, hc⟩
    · intro h
      obtain ⟨hm, hc⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hm, hc⟩
  · intros
    rfl

private lemma lngC_bar_cont (D : Block N) (hD : Physical D T pad f) (hpad : 0 < pad)
    (hend : D.t₀ + D.tf < T + pad) (i : Fin N) :
    ContinuousOn (fun u => D.bar u i) (Icc 0 D.tf) := by
  have hc : ContinuousOn (fun u : ℝ => (D.t₀ + u, (D.t₀, D.γ 0 i))) (Icc 0 D.tf) :=
    (continuousOn_const.add continuousOn_id).prodMk (continuousOn_const.prodMk continuousOn_const)
  refine hD.flow.joint_continuous.comp hc ?_
  intro u hu
  obtain ⟨hu₀, hu₁⟩ := hu
  simp only [paddedWindow, mem_prod, mem_Ioo, mem_univ, and_true]
  exact ⟨⟨by linarith [hD.start.1], by linarith⟩,
    ⟨by linarith [hD.start.1], by linarith [hD.start.2]⟩⟩

lemma lngC_shell_integrable (D : Block N) (hD : Physical D T pad f) (hN : 2 ≤ N)
    (hpad : 0 < pad) (hend : D.t₀ + D.tf < T + pad) (H : Entries N) (U : ℝ)
    (i : Fin N) {t : ℝ} (ht : t ∈ Icc 0 D.tf) :
    IntegrableOn (lngC_shell D H U i) (Ioc 0 t) := by
  have hmeas (l : Fin N) :
      MeasurableSet (Icc 0 D.tf ∩ {u | l ∈ cur D H u ∧ lngC_ShellContact D U u l i}) := by
    have hr := (lngA_closed_r D hD l i (sc xb N)).measurableSet
    have hv : ContinuousOn (fun u => ‖(D.γ u l).2 - (D.bar u i).2‖) (Icc 0 D.tf) :=
      ((lngA_phys_vel D hD l).sub
        (continuous_snd.comp_continuousOn (lngC_bar_cont D hD hpad hend i))).norm
    have hlo : MeasurableSet (Icc 0 D.tf ∩ {u | U / 2 ≤ ‖(D.γ u l).2 - (D.bar u i).2‖}) :=
      (hv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).measurableSet
    have hhi : MeasurableSet (Icc 0 D.tf ∩ {u | ‖(D.γ u l).2 - (D.bar u i).2‖ ≤ 2 * U}) :=
      (hv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).measurableSet
    convert (lngC_cur_meas D H l).inter (hr.inter (hlo.inter hhi)) using 1
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, lngC_ShellContact]
    tauto
  have hint := integrableOn_filter_sum (fun u l => D.F u l i)
    (fun u l => l ∈ cur D H u ∧ lngC_ShellContact D U u l i)
    (fun l => lngA_phys_F D hD hN l i) hmeas
  have hsub : Ioc (0 : ℝ) t ⊆ Icc 0 D.tf := fun _ hu => ⟨hu.1.le, hu.2.trans ht.2⟩
  refine (hint.mono_set hsub).congr_fun ?_ measurableSet_Ioc
  intro u _
  unfold lngC_shell
  apply Finset.sum_congr
  · ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · intros
    rfl

lemma lngC_shell_nonneg (D : Block N) (H : Entries N) (U : ℝ) (i : Fin N) (u : ℝ) :
    0 ≤ lngC_shell D H U i u := by
  unfold lngC_shell
  refine Finset.sum_nonneg fun l _ => ?_
  unfold S3.Block.F Sparse.pairF
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (norm_nonneg _)

lemma lngC_shell_contact (D : Block N) (H : Entries N) (U : ℝ) (i : Fin N) (u : ℝ)
    (h : 0 < lngC_shell D H U i u) :
    ∃ l ∈ cur D H u, lngC_ShellContact D U u l i ∧ 0 < D.F u l i := by
  by_contra! hnone
  have hle : lngC_shell D H U i u ≤ 0 := by
    unfold lngC_shell
    refine Finset.sum_nonpos fun l hl => ?_
    obtain ⟨hlcur, hlcontact⟩ := Finset.mem_filter.1 hl
    exact hnone l hlcur hlcontact
  exact (not_lt_of_ge hle) h

end ChaosF.Proofs
