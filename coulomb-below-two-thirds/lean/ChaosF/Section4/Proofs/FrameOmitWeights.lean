module
public import ChaosF.Section4.Proofs.FrameOmitPairs
public import ChaosF.Section9.Proofs.OmiProjection
public import RepulsiveChaos.Blocks.Score

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory ChaosF.S9
open scoped RealInnerProductSpace

noncomputable def frameOmitDist {N : ℕ} (Z : Config N) (i j : Fin N) : ℝ := ‖(Z i).1-(Z j).1‖
noncomputable def frameOmitForce {N : ℕ} (E : Env) (Z : Config N) (i j : Fin N) : ℝ :=
  charge N*‖E.K N ((Z i).1-(Z j).1)‖
noncomputable def frameOmitProjW {N : ℕ} (Z : Config N) (i j : Fin N) : ℝ :=
  charge N*(1+‖(Z i).2‖+‖(Z j).2‖)
noncomputable def frameOmitFarW {N : ℕ} (E : Env) (Z : Config N) (i j : Fin N) : ℝ :=
  if dm N≤frameOmitDist Z i j ∧ frameOmitDist Z i j≤2*scTau N then frameOmitForce E Z i j else 0
noncomputable def frameOmitProjRow {N : ℕ} (Z : Config N) (S : Finset (Fin N)) : ℝ :=
  ∑ i∈Sᶜ,∑ j∈Finset.univ.erase i,frameOmitProjW Z i j
noncomputable def frameOmitFarRow {N : ℕ} (E : Env) (Z : Config N) (S : Finset (Fin N)) : ℝ :=
  ∑ i∈Sᶜ,∑ j∈Finset.univ.erase i,frameOmitFarW E Z i j
noncomputable def frameOmitMixedRow {N : ℕ} (E : Env) (Z : Config N) (J : Finset (Fin N)) : ℝ :=
  ∑ i∈J,∑ j∈Finset.univ.filter (fun j=>j∉J ∧ frameOmitDist Z i j≤dm N),frameOmitForce E Z i j
noncomputable def frameOmitRegular {N : ℕ} (E : Env) (Z : Config N) (S J : Finset (Fin N)) : ℝ :=
  ∑ i∈Sᶜ\J,∑ j∈(Sᶜ\J).filter (fun j=>i<j ∧ frameOmitDist Z i j<dm N),Fω E Z i j
noncomputable def frameOmitInner {N : ℕ} (E : Env) (Z : Config N) (J : Finset (Fin N)) (u : ℝ) : ℝ :=
  charge N*∑ i∈J,∑ j∈J.filter (fun j=>i<j ∧ frameOmitDist Z i j<dm N),pairScore E.f (E.K N) u (Z i) (Z j)
noncomputable def frameOmitAbs {N : ℕ} (I : Step N) (E : Env) (Z : Config N) (S : Finset (Fin N)) : ℝ :=
  ∑ i∈Sᶜ,∑ j∈Sᶜ.filter (fun j=>i<j ∧ frameOmitDist Z i j<I.d ∧ ¬(i∈I.J ∧ j∈I.J)),Fω E Z i j

theorem frame_omit_dist_symm {N : ℕ} (Z : Config N) (i j : Fin N) :
    frameOmitDist Z i j=frameOmitDist Z j i := norm_sub_rev _ _

theorem frame_omit_force_symm {N : ℕ} (E : Env) (Z : Config N) (i j : Fin N) :
    frameOmitForce E Z i j=frameOmitForce E Z j i := by
  unfold frameOmitForce Env.K
  rw [←neg_sub,coreForce_neg,norm_neg]

theorem frame_omit_force_nonneg {N : ℕ} (E : Env) (Z : Config N) (i j : Fin N) :
    0≤frameOmitForce E Z i j := by unfold frameOmitForce charge; positivity

theorem frame_omit_near_eq {N : ℕ} (E : Env) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (hτ : 0<scTau N) (x : Pos) (hx : ‖x‖≤scTau N) : nearK E χ N x=E.K N x := by
  unfold nearK radialForce
  rw [hχ.inner _ ((div_le_one hτ).2 hx),one_smul]

theorem frame_omit_near_norm {N : ℕ} (E : Env) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (x : Pos) : ‖nearK E χ N x‖≤‖E.K N x‖ :=
  omi_radial_norm hχ _ _ _

theorem frame_omit_near_zero {N : ℕ} (E : Env) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (hτ : 0<scTau N) (x : Pos) (hx : 2*scTau N<‖x‖) : nearK E χ N x=0 := by
  unfold nearK radialForce
  rw [hχ.outer _ ((le_div_iff₀ hτ).2 hx.le),zero_smul]

/-- Pair-score absolute control uses the true min(1, position+velocity)
weight, not a uniform velocity bound for an omitted label. -/
theorem frame_omit_score_pair_bound {N : ℕ} (E : Env) (Z : Config N) (u : ℝ)
    (K : Pos→Pos) (Cs : ℝ) (hCs : 0≤Cs)
    (h : ∀ z z',‖score E.f u z-score E.f u z'‖≤Cs*min 1 (‖z.1-z'.1‖+‖z.2-z'.2‖))
    (i j : Fin N) :
    |charge N*pairScore E.f K u (Z i) (Z j)|≤
      Cs*(charge N*‖K ((Z i).1-(Z j).1)‖*min 1 (frameOmitDist Z i j+‖(Z i).2-(Z j).2‖)) := by
  have hq : 0≤charge N := by unfold charge; positivity
  unfold pairScore frameOmitDist
  rw [abs_mul,abs_of_nonneg hq]
  calc
    _ ≤ charge N*(‖score E.f u (Z i)-score E.f u (Z j)‖*‖K ((Z i).1-(Z j).1)‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hq
    _ ≤ charge N*(Cs*min 1 (‖(Z i).1-(Z j).1‖+‖(Z i).2-(Z j).2‖)*‖K ((Z i).1-(Z j).1)‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h (Z i) (Z j)) (norm_nonneg _)) hq
    _ = _ := by ring

theorem frame_omit_gate_tri {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S B : Finset ι) (P : ι→ι→Prop) (w : ι→ι→ℝ)
    (hB : frameOmitTri B⊆frameOmittedTri S) :
    ∑ p∈frameOmittedTri S,(if p.1∈B ∧ p.2∈B ∧ P p.1 p.2 then w p.1 p.2 else 0)=
      ∑ i∈B,∑ j∈B.filter (fun j=>i<j ∧ P i j),w i j := by
  classical
  have he : (frameOmittedTri S).filter (fun p=>p.1∈B ∧ p.2∈B ∧ P p.1 p.2)=
      (frameOmitTri B).filter (fun p=>P p.1 p.2) := by
    ext p
    simp only [mem_filter,frame_omit_tri_mem]
    constructor
    · intro hp
      exact ⟨⟨hp.2.1,hp.2.2.1,(frame_omitted_mem _ _).mp hp.1 |>.1⟩,hp.2.2.2⟩
    · intro hp
      exact ⟨hB ((frame_omit_tri_mem _ _).mpr hp.1),hp.1.1,hp.1.2.1,hp.2⟩
  rw [←sum_filter,he]
  simp only [frameOmitTri,filter_filter,sum_filter,sum_product]

end ChaosF.Proofs
