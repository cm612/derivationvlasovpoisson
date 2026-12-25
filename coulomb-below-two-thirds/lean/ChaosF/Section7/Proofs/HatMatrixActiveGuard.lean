module
public import ChaosF.Section7.Proofs.HatMatrixPairRowJets
public import ChaosF.Section7.Proofs.HatMatrixActiveTest

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

noncomputable def hatMatrixRow {N : ℕ} (F : Pred) (L : Restart N) (Zh : Config N) (i j : Fin N) : ℝ :=
  ∑ k∈(Finset.univ.erase i).erase j,coarseB F N L.I.a (Zh i) (Zh k)

def hatMatrixActiveGuard {N : ℕ} (F : Pred) (L : Restart N) (B : ℝ) (i j : Fin N)
    (p : Config N×(Fin N→Pos)) : Prop :=
  hatMatrixRow F L p.1 i j≤B ∧ hatMatrixRow F L p.1 j i≤B ∧
  scBf N/4≤spd F L false p.1 i j ∧
  ‖(p.1 i).2‖≤logScale N^2 ∧ ‖(p.1 j).2‖≤logScale N^2 ∧
  F.mult L.I.a (shift p.1 p.2) i j≠0

attribute [local irreducible] coarseB

theorem hat_matrix_row_meas {N : ℕ} {F : Pred} (L : Restart N)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hpad : scTau N≤pad/2) (i j : Fin N) :
    Measurable (fun Zh : Config N=>hatMatrixRow F L Zh i j) := by
  have h : Measurable (Function.uncurry (coarseB F N L.I.a)) :=
    (coarseBC_meas L.I.a P Bs T pad Cf cf hF hpad).1
  have hk (k : Fin N) : Measurable (fun Zh : Config N=>coarseB F N L.I.a (Zh i) (Zh k)) := by
    have hv : Measurable (fun Zh : Config N=>(Zh i,Zh k)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply k)
    exact h.comp hv
  have H : Measurable (fun Zh : Config N=>∑ k∈(Finset.univ.erase i).erase j,coarseB F N L.I.a (Zh i) (Zh k)) := Finset.measurable_sum _ (fun k _=>hk k)
  exact H

theorem hat_matrix_active_guard_meas {N : ℕ} {F : Pred} (L : Restart N)
    (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf B : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hpad : scTau N≤pad/2) (i j : Fin N) :
    MeasurableSet {p : Config N×(Fin N→Pos)|hatMatrixActiveGuard F L B i j p} := by
  have hrow (i j : Fin N) : Measurable (fun p : Config N×(Fin N→Pos)=>hatMatrixRow F L p.1 i j) := (hat_matrix_row_meas L P Bs T pad Cf cf hF hpad i j).comp measurable_fst
  have hspd : Measurable (fun p : Config N×(Fin N→Pos)=>spd F L false p.1 i j) :=
    (xv_speed_meas L.I.a i j P Bs T pad Cf cf hF).norm.comp measurable_fst
  have hm : Measurable (fun p : Config N×(Fin N→Pos)=>F.mult L.I.a (shift p.1 p.2) i j) :=
    (xv_mult_meas L.I.a i j P Bs T pad Cf cf hF (hF.prof.symm ▸ hP)).comp (by unfold shift; fun_prop)
  have hv (k : Fin N) : Measurable (fun p : Config N×(Fin N→Pos)=>‖(p.1 k).2‖) :=
    ((measurable_pi_apply k).comp measurable_fst).snd.norm
  exact (measurableSet_le (hrow i j) measurable_const).inter
    ((measurableSet_le (hrow j i) measurable_const).inter
      ((measurableSet_le measurable_const hspd).inter
        ((measurableSet_le (hv i) measurable_const).inter
          ((measurableSet_le (hv j) measurable_const).inter
            (measurableSet_eq_fun hm measurable_const).compl))))

theorem hat_matrix_active_guard_of_coarse {N : ℕ} {F : Pred} (L : Restart N)
    (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf A Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2)
    (hR : 0<scRf N) (hτ : 0<scTau N)
    (hf : 4*scRf N≤2*scYf N) (hy : 4*scRf N≤2*scYv N) (hu : 4*scRf N≤2*scUv N)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N)≤scBf N/2) (hRbf : 16*scRf N≤scBf N)
    (Zh : Config N) (ξ : Fin N→Pos) (hξ : ∀ k,‖ξ k‖≤1)
    (S : Finset (Fin N)) (hS : F.Coarse L.I.a Zh A Λ S) (i j : Fin N) (hi : i∈S) (hj : j∈S)
    (hm : F.mult L.I.a (shift Zh ξ) i j≠0) (hfast : scBf N/2≤spd F L false (shift Zh ξ) i j) :
    hatMatrixActiveGuard F L ((125000/gz 2 N)*Λ) i j (Zh,ξ) := by
  have hm₁ : 0<F.mult L.I.a (shift Zh ξ) i j :=
    lt_of_le_of_ne (cap_mult_unit L.I.a _ (hF.prof.symm ▸ hP) i j).1 (Ne.symm hm)
  have hm₂ : 0<F.mult L.I.a (shift Zh ξ) j i := by rwa [cap_mult_symm]
  have H₁ := signed_incr_coarse_row_sum L.I.a Zh ξ P Bs T pad Cf cf A Λ hF (hF.prof.symm ▸ hP)
      S hS i j hi hexp hξ hR hτ hf hy hu hm₁
  have H₂ := signed_incr_coarse_row_sum L.I.a Zh ξ P Bs T pad Cf cf A Λ hF (hF.prof.symm ▸ hP)
      S hS j i hj hexp hξ hR hτ hf hy hu hm₂
  simp only [coarseB_eq] at H₁ H₂
  exact ⟨H₁,H₂,(arr_probe_motion L.I.a Zh P Bs T pad Cf cf hF hexp hs hRbf ξ hξ i j hfast).1,
    hS.speed i hi,hS.speed j hj,hm⟩

end ChaosF.Proofs
