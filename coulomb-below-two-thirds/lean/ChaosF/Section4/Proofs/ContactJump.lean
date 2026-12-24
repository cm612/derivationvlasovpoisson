module
public import ChaosF.Section4.Proofs.ContactTestVelocity

@[expose] public section
namespace ChaosF.Proofs
open Set Filter Topology Classical
open scoped ContDiff

/-- Active summands just after and just before a switching time. -/
noncomputable def contactRight {ι : Type*} [Fintype ι] (s t : ι → ℝ) (u : ℝ) : Finset ι :=
  Finset.univ.filter fun j => s j ≤ u ∧ u < t j
noncomputable def contactLeft {ι : Type*} [Fintype ι] (s t : ι → ℝ) (u : ℝ) : Finset ι :=
  Finset.univ.filter fun j => s j < u ∧ u ≤ t j

theorem contact_right_eventual {ι : Type*} [Fintype ι] (s t : ι → ℝ) (u : ℝ) :
    ∀ᶠ w in nhdsWithin u (Ioi u), contactRight s t w = contactRight s t u := by
  have hp : ∀ j, ∀ᶠ w in nhdsWithin u (Ioi u),
      (s j ≤ w ↔ s j ≤ u) ∧ (w < t j ↔ u < t j) := by
    intro j
    have h0 : ∀ᶠ w in nhdsWithin u (Ioi u), u < w := self_mem_nhdsWithin
    by_cases h1 : s j ≤ u <;> by_cases h2 : u < t j
    · filter_upwards [h0, nhdsWithin_le_nhds (Iio_mem_nhds h2)] with w hw hw'
      exact ⟨iff_of_true (h1.trans hw.le) h1,iff_of_true hw' h2⟩
    · filter_upwards [h0] with w hw
      exact ⟨iff_of_true (h1.trans hw.le) h1,iff_of_false (by linarith) h2⟩
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_not_ge h1)),nhdsWithin_le_nhds (Iio_mem_nhds h2)] with w hw hw'
      exact ⟨iff_of_false (not_le.mpr (show w < s j from hw)) h1,iff_of_true hw' h2⟩
    · filter_upwards [h0,nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_not_ge h1))] with w hw hw'
      exact ⟨iff_of_false (not_le.mpr (show w < s j from hw')) h1,iff_of_false (by linarith) h2⟩
  filter_upwards [eventually_all.2 hp] with w hw
  ext j
  simp only [contactRight,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [(hw j).1,(hw j).2]

theorem contact_left_eventual {ι : Type*} [Fintype ι] (s t : ι → ℝ) (u : ℝ) :
    ∀ᶠ w in nhdsWithin u (Iio u), contactRight s t w = contactLeft s t u := by
  have hp : ∀ j, ∀ᶠ w in nhdsWithin u (Iio u),
      (s j ≤ w ↔ s j < u) ∧ (w < t j ↔ u ≤ t j) := by
    intro j
    have h0 : ∀ᶠ w in nhdsWithin u (Iio u), w < u := self_mem_nhdsWithin
    by_cases h1 : s j < u <;> by_cases h2 : u ≤ t j
    · filter_upwards [h0,nhdsWithin_le_nhds (Ioi_mem_nhds h1)] with w hw hw'
      exact ⟨iff_of_true hw'.le h1,iff_of_true (hw.trans_le h2) h2⟩
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h1),nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge h2))] with w hw hw'
      exact ⟨iff_of_true hw.le h1,iff_of_false (not_lt.mpr (show t j ≤ w from le_of_lt hw')) h2⟩
    · filter_upwards [h0] with w hw
      exact ⟨iff_of_false (by linarith) h1,iff_of_true (hw.trans_le h2) h2⟩
    · filter_upwards [h0,nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge h2))] with w hw hw'
      exact ⟨iff_of_false (by linarith) h1,iff_of_false (not_lt.mpr (show t j ≤ w from le_of_lt hw')) h2⟩
  filter_upwards [eventually_all.2 hp] with w hw
  ext j
  simp only [contactRight,contactLeft,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [(hw j).1,(hw j).2]

theorem contact_Ag_smooth (F : ℝ × Phase → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => Work.Ag (fun u z => F (u,z)) p.1 p.2.1 p.2.2) := by
  unfold Work.Ag
  have hF' : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry
      (fun (p : ℝ × Phase) w => F (p.1,(p.2.1,w)))) :=
    hF.comp (by fun_prop)
  exact hF'.fderiv (contDiff_snd.comp contDiff_snd) (by simp)

theorem contact_Hg_smooth (F : ℝ × Phase → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => Work.Hg (fun u z => F (u,z)) p.1 p.2.1 p.2.2) := by
  let A := fun p : ℝ × Phase => Work.Ag (fun u z => F (u,z)) p.1 p.2.1 p.2.2
  have hA : ContDiff ℝ (⊤ : ℕ∞) A := contact_Ag_smooth F hF
  have hA' : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry
      (fun (p : ℝ × Phase) w => A (p.1,(p.2.1,w)))) :=
    hA.comp (by fun_prop)
  exact hA'.fderiv (contDiff_snd.comp contDiff_snd) (by simp)

theorem contact_Hg_sum {ι : Type*} (A : Finset ι) (F : ι → ℝ × Phase → ℝ)
    (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j)) (u : ℝ) (x v : Pos) :
    Work.Hg (fun u z => ∑ j ∈ A,F j (u,z)) u x v =
      ∑ j ∈ A, Work.Hg (fun u z => F j (u,z)) u x v := by
  have hAg : (fun v => Work.Ag (fun u z => ∑ j ∈ A,F j (u,z)) u x v) =
      fun v => ∑ j ∈ A, Work.Ag (fun u z => F j (u,z)) u x v := by
    funext w
    unfold Work.Ag
    have hsm (j : ι) : ContDiff ℝ (⊤ : ℕ∞) (fun v : Pos => F j (u,(x,v))) :=
      (hF j).comp (show ContDiff ℝ (⊤ : ℕ∞) (fun v : Pos => (u,(x,v))) by fun_prop)
    exact fderiv_fun_sum (fun j hj => ((hsm j).differentiable (by simp)).differentiableAt)
  unfold Work.Hg
  rw [hAg]
  have hsm (j : ι) : ContDiff ℝ (⊤ : ℕ∞) (fun v => Work.Ag (fun u z => F j (u,z)) u x v) :=
    (contact_Ag_smooth (F j) (hF j)).comp (show ContDiff ℝ (⊤ : ℕ∞) (fun v : Pos => (u,(x,v))) by fun_prop)
  exact fderiv_fun_sum (fun j hj => ((hsm j).differentiable (by simp)).differentiableAt)

/-- The jump is the difference of the Hessians of the right and left
active sums. Simultaneous insertions and removals are allowed. -/
theorem contact_jump_eq {ι : Type*} [Fintype ι] (s t : ι → ℝ)
    (F : ι → ℝ × Phase → ℝ) (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j))
    (u : ℝ) (x v : Pos) :
    Work.jump (contact_test s t F) u x v =
      (∑ j ∈ contactRight s t u,Work.Hg (fun a z => F j (a,z)) u x v) -
        ∑ j ∈ contactLeft s t u,Work.Hg (fun a z => F j (a,z)) u x v := by
  let R := contactRight s t u
  let L := contactLeft s t u
  let FR : ℝ × Phase → ℝ := fun p => ∑ j ∈ R, F j p
  let FL : ℝ × Phase → ℝ := fun p => ∑ j ∈ L, F j p
  have hR : Continuous (fun a => Work.Hg (fun b z => FR (b,z)) a x v) :=
    (contact_Hg_smooth FR (ContDiff.sum fun j _ => hF j)).continuous.comp (show Continuous (fun a : ℝ => (a,(x,v))) by fun_prop)
  have hL : Continuous (fun a => Work.Hg (fun b z => FL (b,z)) a x v) :=
    (contact_Hg_smooth FL (ContDiff.sum fun j _ => hF j)).continuous.comp (show Continuous (fun a : ℝ => (a,(x,v))) by fun_prop)
  have heR : (fun a => Work.Hg (contact_test s t F) a x v) =ᶠ[nhdsWithin u (Ioi u)]
      (fun a => Work.Hg (fun b z => FR (b,z)) a x v) := by
    filter_upwards [contact_right_eventual s t u] with a ha
    have he : contact_test s t F a = fun z => FR (a,z) := by
      funext z
      change ∑ j ∈ contactRight s t a,F j (a,z) = ∑ j ∈ R,F j (a,z)
      rw [ha]
    simp only [Work.Hg,Work.Ag,he]
  have heL : (fun a => Work.Hg (contact_test s t F) a x v) =ᶠ[nhdsWithin u (Iio u)]
      (fun a => Work.Hg (fun b z => FL (b,z)) a x v) := by
    filter_upwards [contact_left_eventual s t u] with a ha
    have he : contact_test s t F a = fun z => FL (a,z) := by
      funext z
      change ∑ j ∈ contactRight s t a,F j (a,z) = ∑ j ∈ L,F j (a,z)
      rw [ha]
    simp only [Work.Hg,Work.Ag,he]
  have hTR := (hR.continuousWithinAt (s := Ioi u) (x := u)).tendsto.congr' heR.symm
  have hTL := (hL.continuousWithinAt (s := Iio u) (x := u)).tendsto.congr' heL.symm
  unfold Work.jump
  rw [hTR.limUnder_eq,hTL.limUnder_eq]
  unfold FR FL
  rw [contact_Hg_sum R F hF,contact_Hg_sum L F hF]

theorem contact_Hg_norm (g : ℝ → Phase → ℝ) (u : ℝ) (x v : Pos) :
    ‖Work.Hg g u x v‖ = ‖iteratedFDeriv ℝ 2 (fun v => g u (x,v)) v‖ := by
  unfold Work.Hg Work.Ag
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]

/-- Common active summands cancel, without imposing any condition on their signs. -/
theorem contact_sum_difference {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    (R L : Finset ι) (H : ι → E) :
    (∑ j ∈ R,H j) - ∑ j ∈ L,H j = (∑ j ∈ R \ L,H j) - ∑ j ∈ L \ R,H j := by
  have hr : R \ (R ∩ L) = R \ L := by ext j; simp
  have hl : L \ (R ∩ L) = L \ R := by ext j; simp
  have heR := Finset.sum_sdiff (f:=H) (Finset.inter_subset_left : R ∩ L ⊆ R)
  have heL := Finset.sum_sdiff (f:=H) (Finset.inter_subset_right : R ∩ L ⊆ L)
  rw [hr] at heR
  rw [hl] at heL
  rw [← heR,← heL]
  abel

theorem contact_sum_difference_bound {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    (R L : Finset ι) (H : ι → E) (F : ι → ℝ) (C : ℝ)
    (hC : ∀ j ∈ (R \ L) ∪ (L \ R), ‖H j‖ ≤ C*F j) :
    ‖(∑ j ∈ R,H j) - ∑ j ∈ L,H j‖ ≤
      C*((∑ j ∈ R \ L,F j)+∑ j ∈ L \ R,F j) := by
  rw [contact_sum_difference R L H]
  calc
    _ ≤ ‖∑ j ∈ R \ L,H j‖ + ‖∑ j ∈ L \ R,H j‖ := norm_sub_le _ _
    _ ≤ (∑ j ∈ R \ L,‖H j‖) + ∑ j ∈ L \ R,‖H j‖ :=
      add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ (∑ j ∈ R \ L,C*F j) + ∑ j ∈ L \ R,C*F j :=
      add_le_add (Finset.sum_le_sum fun j hj => hC j (Finset.mem_union_left _ hj))
        (Finset.sum_le_sum fun j hj => hC j (Finset.mem_union_right _ hj))
    _ = _ := by simp only [← Finset.mul_sum,mul_add]

/-- The cancellation of the summands active on both sides of the jump
leaves only the individual insertions and removals. -/
theorem contact_jump_bound {ι : Type*} [Fintype ι] (s t : ι → ℝ)
    (F : ι → ℝ × Phase → ℝ) (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j))
    (u : ℝ) (x v : Pos) (C : ℝ)
    (hC : ∀ j ∈ (contactRight s t u \ contactLeft s t u) ∪ (contactLeft s t u \ contactRight s t u),
      ‖iteratedFDeriv ℝ 2 (fun v => F j (u,(x,v))) v‖ ≤ C * F j (u,(x,v))) :
    ‖Work.jump (contact_test s t F) u x v‖ ≤
      C * ((∑ j ∈ contactRight s t u \ contactLeft s t u,F j (u,(x,v))) +
        ∑ j ∈ contactLeft s t u \ contactRight s t u,F j (u,(x,v))) := by
  classical
  rw [contact_jump_eq s t F hF]
  refine contact_sum_difference_bound (contactRight s t u) (contactLeft s t u) (fun j => Work.Hg (fun a z => F j (a,z)) u x v) (fun j => F j (u,(x,v))) C ?_
  intro j hj
  exact (contact_Hg_norm (fun a z => F j (a,z)) u x v).trans_le (hC j hj)

end ChaosF.Proofs
