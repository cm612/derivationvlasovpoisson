module
public import ChaosF.Section4.Proofs.FrameOmitWeights
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelTime

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory ChaosF.S9

noncomputable def frameOmitMixedW {N : ℕ} (E : Env) (X : Config N) (J : Finset (Fin N)) (i j : Fin N) : ℝ :=
  if frameOmitDist X i j < dm N ∧ ((i∈J ∧ j∉J)∨(j∈J ∧ i∉J)) then frameOmitForce E X i j else 0
noncomputable def frameOmitRegW {N : ℕ} (E : Env) (X : Config N) (S J : Finset (Fin N)) (i j : Fin N) : ℝ :=
  if i∈Sᶜ\J ∧ j∈Sᶜ\J ∧ frameOmitDist X i j < dm N then Fω E X i j else 0

theorem frame_omit_mixed_bound {N : ℕ} (E : Env) (X : Config N) (S J : Finset (Fin N)) :
    ∑ p∈frameOmittedTri S,frameOmitMixedW E X J p.1 p.2≤frameOmitMixedRow E X J := by
  classical
  have hsub : frameOmittedTri S⊆frameOmitTri Finset.univ := sdiff_subset
  calc
    _ ≤ ∑ p∈frameOmitTri (Finset.univ : Finset (Fin N)),frameOmitMixedW E X J p.1 p.2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>by unfold frameOmitMixedW; split; exact frame_omit_force_nonneg E X p.1 p.2; exact le_rfl)
    _ = ∑ p∈(frameOmitTri (Finset.univ : Finset (Fin N))).filter
      (fun p=>frameOmitDist X p.1 p.2 < dm N ∧ ((p.1∈J ∧ p.2∉J)∨(p.2∈J ∧ p.1∉J))),frameOmitForce E X p.1 p.2 := by
      simp only [frameOmitMixedW,sum_filter]
    _ ≤ ∑ i∈J,∑ j∈Finset.univ.filter (fun j=>j∉J ∧ frameOmitDist X i j < dm N),frameOmitForce E X i j :=
      frame_omit_mixed_rows J (fun i j=>frameOmitDist X i j < dm N)
        (fun i j=>by rw [frame_omit_dist_symm X i j]) _ (frame_omit_force_nonneg E X) (frame_omit_force_symm E X)
    _ ≤ _ := sum_le_sum fun i _=>sum_le_sum_of_subset_of_nonneg
      (fun j hj=>mem_filter.mpr ⟨Finset.mem_univ _,(mem_filter.mp hj).2.1,(mem_filter.mp hj).2.2.le⟩)
      (fun j _ _=>frame_omit_force_nonneg E X i j)

theorem frame_omit_reg_sum {N : ℕ} (E : Env) (X : Config N) (S J : Finset (Fin N)) :
    ∑ p∈frameOmittedTri S,frameOmitRegW E X S J p.1 p.2=frameOmitRegular E X S J := by
  unfold frameOmitRegW frameOmitRegular
  refine frame_omit_gate_tri S (Sᶜ\J) (fun i j=>frameOmitDist X i j < dm N) (Fω E X) ?_
  intro p hp
  have h := (frame_omit_tri_mem _ _).mp hp
  exact (frame_omitted_mem _ _).mpr ⟨h.2.2,Or.inl (Finset.mem_compl.mp (Finset.mem_sdiff.mp h.1).1)⟩

theorem frame_omit_far_bound {N : ℕ} (E : Env) (X : Config N) (S : Finset (Fin N)) :
    ∑ p∈frameOmittedTri S,frameOmitFarW E X p.1 p.2≤frameOmitFarRow E X S := by
  apply frame_omitted_rows
  · intro i j
    unfold frameOmitFarW
    split
    · exact frame_omit_force_nonneg E X i j
    · exact le_rfl
  · intro i j
    unfold frameOmitFarW
    rw [frame_omit_dist_symm X i j,frame_omit_force_symm E X i j]

theorem frame_omit_proj_bound {N : ℕ} (X : Config N) (S : Finset (Fin N)) :
    ∑ p∈frameOmittedTri S,frameOmitProjW X p.1 p.2≤frameOmitProjRow X S := by
  apply frame_omitted_rows
  · intro i j
    unfold frameOmitProjW charge
    positivity
  · intro i j
    unfold frameOmitProjW
    ring

set_option maxHeartbeats 700000 in
/-- Pointwise omitted-work decomposition. The all-J close contribution
remains signed; only the non-J close pairs and the far rows are put
under absolute values. This preserves the block cancellation. -/
theorem frame_omit_pointwise {N : ℕ} (I : Step N) (E : Env) (Z : ℝ→Config N) (S : Finset (Fin N))
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (u : ℝ) (hu : u∈Icc I.a I.b)
    {Λ : ℝ} {m : ℕ} (hList : I.IsList Z Λ m S)
    (hτ : 0 < scTau N) (hdm : dm N≤I.d) (hdτ : I.d≤2*scTau N) (hdmτ : dm N≤scTau N)
    (Cp Cs : ℝ) (hCp : 0≤Cp) (hCs : 0≤Cs)
    (hProj : ∀ z z' : Phase,|centredS E.s E.f (nearK E χ N) u z z'-pairS E.s (nearK E χ N) u z z'|≤
      Cp*scTau N*(1+‖z.2‖+‖z'.2‖))
    (hScore : ∀ z z' : Phase,‖E.s u z-E.s u z'‖≤Cs*min 1 (‖z.1-z'.1‖+‖z.2-z'.2‖)) :
    |scoreSumS E.s E.f (nearK E χ N) u (Z u)-
      charge N*pairSum S (centredS E.s E.f (nearK E χ N) u) (Z u)-frameOmitInner E (Z u) I.J u|≤
      Cp*scTau N*frameOmitProjRow (Z u) S+
        Cs*(frameOmitFarRow E (Z u) S+frameOmitMixedRow E (Z u) I.J+frameOmitRegular E (Z u) S I.J) := by
  classical
  let X := Z u
  let J := I.J
  let O := frameOmittedTri S
  let f := fun i j=>charge N*centredS E.s E.f (nearK E χ N) u (X i) (X j)
  let g := fun i j=>charge N*pairS E.s (nearK E χ N) u (X i) (X j)
  let k := fun i j=>if i∈J ∧ j∈J ∧ frameOmitDist X i j < dm N then charge N*pairS E.s (E.K N) u (X i) (X j) else 0
  have hq : 0≤charge N := by unfold charge; positivity
  have hJ : frameOmitTri J⊆O := by
    intro p hp
    have h := (frame_omit_tri_mem _ _).mp hp
    exact (frame_omitted_mem _ _).mpr ⟨h.2.2,Or.inl (fun hi=>Finset.disjoint_left.mp hList.avoid hi h.1)⟩
  have hinner : ∑ p∈O,k p.1 p.2=frameOmitInner E X J u := by
    unfold O k frameOmitInner
    have h := frame_omit_gate_tri S J
      (fun i j=>frameOmitDist X i j < dm N)
      (fun i j=>charge N*pairS E.s (E.K N) u (X i) (X j)) hJ
    refine h.trans ?_
    simp only [Finset.mul_sum]
  have hf : scoreSumS E.s E.f (nearK E χ N) u X-charge N*pairSum S (centredS E.s E.f (nearK E χ N) u) X=
      ∑ p∈O,f p.1 p.2 := by
    rw [←frame_omitted_sum]
    simp only [scoreSumS,pairSum,frameFinePairs,f,mul_sum]
  have hsplit : scoreSumS E.s E.f (nearK E χ N) u X-charge N*pairSum S (centredS E.s E.f (nearK E χ N) u) X-
      frameOmitInner E X J u =
      (∑ p∈O,(f p.1 p.2-g p.1 p.2))+(∑ p∈O,(g p.1 p.2-k p.1 p.2)) := by
    rw [hf,←hinner,sum_sub_distrib,sum_sub_distrib]; ring
  have hPsum : |∑ p∈O,(f p.1 p.2-g p.1 p.2)|≤Cp*scTau N*frameOmitProjRow X S := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ p∈O,Cp*scTau N*frameOmitProjW X p.1 p.2 := by
        apply sum_le_sum
        intro p hp
        unfold f g frameOmitProjW
        rw [←mul_sub,abs_mul,abs_of_nonneg hq]
        exact (mul_le_mul_of_nonneg_left (hProj (X p.1) (X p.2)) hq).trans_eq (by ring)
      _ ≤ _ := by
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (frame_omit_proj_bound X S) (by unfold scTau powScale; positivity)
  have hg (i j : Fin N) : |g i j|≤Cs*frameOmitForce E X i j := by
    refine (frame_omit_score_pair_bound E X u (nearK E χ N) Cs hCs hScore i j).trans ?_
    unfold frameOmitForce
    have hN := frame_omit_near_norm (N:=N) E χ hχ ((X i).1-(X j).1)
    have hω : 0≤min 1 (frameOmitDist X i j+‖(X i).2-(X j).2‖) := le_min zero_le_one (by unfold frameOmitDist; positivity)
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hq) hω).trans
        (mul_le_of_le_one_right (frame_omit_force_nonneg E X i j) (min_le_left _ _))) hCs
  have hpoint (p : Fin N×Fin N) (hp : p∈O) :
      |g p.1 p.2-k p.1 p.2|≤Cs*(frameOmitFarW E X p.1 p.2+
        frameOmitMixedW E X J p.1 p.2+frameOmitRegW E X S J p.1 p.2) := by
    have hO := (frame_omitted_mem S p).mp hp
    by_cases hc : frameOmitDist X p.1 p.2 < dm N
    · have hBoth := frame_omitted_close_both I Z S hList u hu _ _ hO.1.ne
        (hc.le.trans hdm) hO.2
      have heK : nearK E χ N ((X p.1).1-(X p.2).1)=E.K N ((X p.1).1-(X p.2).1) :=
        frame_omit_near_eq E χ hχ hτ _ (hc.le.trans hdmτ)
      have heRaw : g p.1 p.2=charge N*pairS E.s (E.K N) u (X p.1) (X p.2) := by
        unfold g pairS
        rw [heK]
      by_cases hi : p.1∈J <;> by_cases hj : p.2∈J
      · unfold k frameOmitFarW frameOmitMixedW frameOmitRegW
        simp only [hi,hj,hc,not_le.mpr hc,Finset.mem_sdiff,Finset.mem_compl,hBoth.1,hBoth.2,heRaw,true_and,false_and,and_false,or_self,
          not_true_eq_false,if_true,if_false,sub_self,abs_zero,add_zero,mul_zero,le_refl]
      · unfold k frameOmitFarW frameOmitMixedW frameOmitRegW
        simp only [hi,hj,hc,not_le.mpr hc,Finset.mem_sdiff,Finset.mem_compl,hBoth.1,hBoth.2,true_and,false_and,and_false,
          not_true_eq_false,not_false_eq_true,true_or,if_false,if_true,sub_zero,zero_add,add_zero]
        exact hg _ _
      · unfold k frameOmitFarW frameOmitMixedW frameOmitRegW
        simp only [hi,hj,hc,not_le.mpr hc,Finset.mem_sdiff,Finset.mem_compl,hBoth.1,hBoth.2,true_and,false_and,and_false,
          not_true_eq_false,not_false_eq_true,false_or,if_false,if_true,sub_zero,zero_add,add_zero]
        exact hg _ _
      · unfold k frameOmitFarW frameOmitMixedW frameOmitRegW
        simp only [hi,hj,hc,not_le.mpr hc,Finset.mem_sdiff,Finset.mem_compl,hBoth.1,hBoth.2,true_and,false_and,and_false,
          not_false_eq_true,or_self,if_false,if_true,sub_zero,zero_add]
        rw [heRaw]
        exact frame_omit_score_pair_bound E X u (E.K N) Cs hCs hScore _ _
    · by_cases hfar : frameOmitDist X p.1 p.2≤2*scTau N
      · unfold k frameOmitFarW frameOmitMixedW frameOmitRegW
        simp only [hc,not_lt.mp hc,hfar,and_false,false_and,true_and,if_true,if_false,sub_zero,add_zero]
        exact hg _ _
      · have heK := frame_omit_near_zero E χ hχ hτ ((X p.1).1-(X p.2).1) (lt_of_not_ge hfar)
        have hg0 : g p.1 p.2=0 := by unfold g pairS; rw [heK,inner_zero_right,mul_zero]
        unfold k frameOmitFarW frameOmitMixedW frameOmitRegW
        simp only [hc,hfar,and_false,false_and,if_false,hg0,sub_zero,abs_zero,add_zero,mul_zero,le_refl]
  have hRawSum : |∑ p∈O,(g p.1 p.2-k p.1 p.2)|≤Cs*(frameOmitFarRow E X S+frameOmitMixedRow E X J+frameOmitRegular E X S J) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ p∈O,Cs*(frameOmitFarW E X p.1 p.2+frameOmitMixedW E X J p.1 p.2+frameOmitRegW E X S J p.1 p.2) :=
        sum_le_sum hpoint
      _ ≤ _ := by
        rw [←mul_sum,sum_add_distrib,sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (frame_omit_far_bound E X S) (frame_omit_mixed_bound E X S J))
          (frame_omit_reg_sum E X S J).le) hCs
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hPsum hRawSum)

end ChaosF.Proofs

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory ChaosF.S9

/-- The absolute omitted-work estimate excludes pairs entirely in J.
For its far annulus [dm,d), the same full-force row applies because
d≤2τ. -/
theorem frame_omit_abs_pointwise {N : ℕ} (I : Step N) (E : Env) (X : Config N) (S : Finset (Fin N))
    (hdτ : I.d≤2*scTau N) :
    frameOmitAbs I E X S≤frameOmitFarRow E X S+frameOmitMixedRow E X I.J+frameOmitRegular E X S I.J := by
  classical
  let D := (frameOmitTri Sᶜ).filter (fun p=>frameOmitDist X p.1 p.2 < I.d ∧ ¬(p.1∈I.J∧p.2∈I.J))
  let O := frameOmittedTri S
  have hsub : D⊆O := by
    intro p hp
    have h := (frame_omit_tri_mem _ _).mp (mem_filter.mp hp).1
    exact (frame_omitted_mem S p).mpr ⟨h.2.2,Or.inl (Finset.mem_compl.mp h.1)⟩
  have hD : frameOmitAbs I E X S=∑ p∈D,Fω E X p.1 p.2 := by
    simp only [D,frameOmitAbs,frameOmitTri,filter_filter,sum_filter,Finset.sum_product]
  have hforce (i j : Fin N) : Fω E X i j≤frameOmitForce E X i j := by
    unfold Fω frameOmitForce
    exact mul_le_of_le_one_right (frame_omit_force_nonneg E X i j) (min_le_left _ _)
  have hpoint (p : Fin N×Fin N) (hp : p∈D) :
      Fω E X p.1 p.2≤frameOmitFarW E X p.1 p.2+frameOmitMixedW E X I.J p.1 p.2+frameOmitRegW E X S I.J p.1 p.2 := by
    obtain ⟨hp₁,hpd,hpnot⟩ := mem_filter.mp hp
    obtain ⟨hiD,hjD,_⟩ := (frame_omit_tri_mem _ _).mp hp₁
    by_cases hclose : frameOmitDist X p.1 p.2 < dm N
    · by_cases hi : p.1∈I.J <;> by_cases hj : p.2∈I.J
      · exact (hpnot ⟨hi,hj⟩).elim
      · unfold frameOmitFarW frameOmitMixedW frameOmitRegW
        simp [hi,hj,hclose,not_le.mpr hclose,hiD,hjD,hforce]
      · unfold frameOmitFarW frameOmitMixedW frameOmitRegW
        simp [hi,hj,hclose,not_le.mpr hclose,hiD,hjD,hforce]
      · unfold frameOmitFarW frameOmitMixedW frameOmitRegW
        simp [hi,hj,hclose,not_le.mpr hclose,hiD,hjD]
    · unfold frameOmitFarW frameOmitMixedW frameOmitRegW
      simp [hclose,not_lt.mp hclose,hpd.le.trans hdτ,hforce]
  have hnonneg (p : Fin N×Fin N) :
      0≤frameOmitFarW E X p.1 p.2+frameOmitMixedW E X I.J p.1 p.2+frameOmitRegW E X S I.J p.1 p.2 := by
    unfold frameOmitFarW frameOmitMixedW frameOmitRegW Fω frameOmitForce charge
    split <;> split <;> split <;> positivity
  rw [hD]
  calc
    _ ≤ ∑ p∈D,(frameOmitFarW E X p.1 p.2+frameOmitMixedW E X I.J p.1 p.2+frameOmitRegW E X S I.J p.1 p.2) :=
      sum_le_sum hpoint
    _ ≤ ∑ p∈O,(frameOmitFarW E X p.1 p.2+frameOmitMixedW E X I.J p.1 p.2+frameOmitRegW E X S I.J p.1 p.2) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>hnonneg p)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib]
      exact add_le_add (add_le_add (frame_omit_far_bound E X S) (frame_omit_mixed_bound E X S I.J))
        (frame_omit_reg_sum E X S I.J).le

end ChaosF.Proofs
