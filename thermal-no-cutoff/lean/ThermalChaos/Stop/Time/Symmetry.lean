module
public import ThermalChaos.Stop.Shared.Symmetry
public import ThermalChaos.Stop.Time.Basic

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set

theorem stop_B_perm (g : Geometry) (hg : ValidGeometry g) (ρ : Position g→ℝ)
    {N : ℕ} (X : Fin N→Position g) (π : Equiv.Perm (Fin N)) :
    B g ρ (fun i=>X (π i))=B g ρ X := by
  obtain ⟨_,_,_,_,he,_⟩ := GreenProofs.green_bounds_proof g hg
  have h := unordered_sum_perm (fun i j=>green g ((X i).val-(X j).val))
    (fun i j=>by rw [←neg_sub (X i).val (X j).val,he]) π
  unfold B
  rw [h]
  congr 2
  exact Fintype.sum_equiv π _ _ fun _=>rfl

theorem stop_L_perm (g : Geometry) (hg : ValidGeometry g) (a : ℝ) (ha : 0<a)
    (ρ : Position g→ℝ) {N : ℕ} (X : Fin N→Position g) (π : Equiv.Perm (Fin N)) :
    Lval g a ρ (fun i=>X (π i))=Lval g a ρ X := by
  unfold Lval
  apply Bkernel_perm
  intro x y
  rw [←neg_sub,GreenProofs.ge_smooth_even g hg a ha]

theorem stop_init_perm (g : Geometry) (hg : ValidGeometry g) (a M : ℝ) (ha : 0<a)
    (ρ : Position g→ℝ) {N : ℕ} (Z : Config g N) (π : Equiv.Perm (Fin N)) :
    InitGood g a ρ M (fun i=>Z (π i)) ↔ InitGood g a ρ M Z := by
  have hB := stop_B_perm g hg ρ (configPos Z) π
  have hL := stop_L_perm g hg a ha ρ (configPos Z) π
  have hR := Rval_perm g a (configPos Z) π
  unfold InitGood
  change (|B g ρ (fun i=>configPos Z (π i))|≤M ∧ |Lval g a ρ (fun i=>configPos Z (π i))|≤M ∧
    Rval g a (fun i=>configPos Z (π i))≤50 ∧
    (∀ i j : Fin N,i≠j→4*q N<pairDist g (configPos Z) (π i) (π j))) ↔ _
  rw [hB,hL,hR]
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    refine ⟨h1,h2,h3,fun i j hij=>?_⟩
    simpa only [Equiv.apply_symm_apply] using h4 (π.symm i) (π.symm j) (fun h=>hij (π.symm.injective h))
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨h1,h2,h3,fun i j hij=>h4 (π i) (π j) (fun h=>hij (π.injective h))⟩

theorem stop_twoPairs_unordered (g : Geometry) {N : ℕ} (X : Fin N→Position g) :
    TwoClosePairs g X ↔ ∃ i j k l : Fin N, i≠j ∧ k≠l ∧
      ¬((i=k ∧ j=l) ∨ (i=l ∧ j=k)) ∧
      pairDist g X i j≤2*q N ∧ pairDist g X k l≤2*q N := by
  have hsym (i j : Fin N) : pairDist g X i j=pairDist g X j i := GreenProofs.gf_symm g _ _
  constructor
  · rintro ⟨i,j,k,l,hij,hkl,hd,h1,h2⟩
    refine ⟨i,j,k,l,hij.ne,hkl.ne,?_,h1,h2⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · simp at hd
    · exact (lt_asymm hij hkl)
  · rintro ⟨i,j,k,l,hij,hkl,hd,h1,h2⟩
    rcases lt_or_gt_of_ne hij with hij'|hij'
    · rcases lt_or_gt_of_ne hkl with hkl'|hkl'
      · exact ⟨i,j,k,l,hij',hkl',by tauto,h1,h2⟩
      · exact ⟨i,j,l,k,hij',hkl',by tauto,h1,(hsym k l) ▸ h2⟩
    · rcases lt_or_gt_of_ne hkl with hkl'|hkl'
      · exact ⟨j,i,k,l,hij',hkl',by
          by_contra! hn
          apply hd
          exact Or.inr ⟨hn.2,hn.1⟩,(hsym i j) ▸ h1,h2⟩
      · exact ⟨j,i,l,k,hij',hkl',by
          by_contra! hn
          apply hd
          exact Or.inl ⟨hn.2,hn.1⟩,(hsym i j) ▸ h1,(hsym k l) ▸ h2⟩

theorem stop_twoPairs_perm (g : Geometry) {N : ℕ} (X : Fin N→Position g) (π : Equiv.Perm (Fin N)) :
    TwoClosePairs g (fun i=>X (π i)) ↔ TwoClosePairs g X := by
  rw [stop_twoPairs_unordered,stop_twoPairs_unordered]
  constructor
  · rintro ⟨i,j,k,l,hij,hkl,hd,h1,h2⟩
    exact ⟨π i,π j,π k,π l,fun h=>hij (π.injective h),fun h=>hkl (π.injective h),by simpa only [Equiv.apply_eq_iff_eq] using hd,h1,h2⟩
  · rintro ⟨i,j,k,l,hij,hkl,hd,h1,h2⟩
    refine ⟨π.symm i,π.symm j,π.symm k,π.symm l,fun h=>hij (π.symm.injective h),fun h=>hkl (π.symm.injective h),?_,?_,?_⟩
    · simpa only [Equiv.apply_eq_iff_eq] using hd
    · change pairDist g X (π (π.symm i)) (π (π.symm j))≤2*q N
      simpa using h1
    · change pairDist g X (π (π.symm k)) (π (π.symm l))≤2*q N
      simpa using h2

theorem stop_lowEnergy_perm (g : Geometry) (s : Sign) {N : ℕ} (Z : Config g N) (π : Equiv.Perm (Fin N)) :
    LowEnergy g s (fun i=>Z (π i)) ↔ LowEnergy g s Z := by
  constructor
  · rintro ⟨i,j,hij,h⟩
    exact ⟨π i,π j,fun he=>hij (π.injective he),h⟩
  · rintro ⟨i,j,hij,h⟩
    refine ⟨π.symm i,π.symm j,fun he=>hij (π.symm.injective he),?_⟩
    change relEnergy g s Z (π (π.symm i)) (π (π.symm j))≤ -1
    simpa using h

theorem stop_closeReach_perm (g : Geometry) {N : ℕ} (X : Fin N→Position g) (π : Equiv.Perm (Fin N)) :
    CloseReach g (fun i=>X (π i)) ↔ CloseReach g X := by
  constructor
  · rintro ⟨i,j,hij,h⟩
    exact ⟨π i,π j,fun he=>hij (π.injective he),h⟩
  · rintro ⟨i,j,hij,h⟩
    refine ⟨π.symm i,π.symm j,fun he=>hij (π.symm.injective he),?_⟩
    change pairDist g X (π (π.symm i)) (π (π.symm j))≤(q N)^2
    simpa using h

theorem stop_event_perm (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a : ℝ) (ha : 0<a)
    (ρ : Position g→ℝ) (M A t : ℝ) {N : ℕ} (Z : Config g N) (π : Equiv.Perm (Fin N)) :
    StopEvent g s a ρ M A t (fun i=>Z (π i))↔StopEvent g s a ρ M A t Z := by
  unfold StopEvent
  change (Kfun M A t≤|Lval g a ρ (fun i=>configPos Z (π i))| ∨
    100≤Rval g a (fun i=>configPos Z (π i)) ∨ TwoClosePairs g (fun i=>configPos Z (π i)) ∨
    LowEnergy g s (fun i=>Z (π i)) ∨ CloseReach g (fun i=>configPos Z (π i))) ↔ _
  rw [stop_L_perm g hg a ha,Rval_perm,stop_twoPairs_perm,stop_lowEnergy_perm,stop_closeReach_perm]

theorem stopTime_perm (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a : ℝ) (ha : 0<a)
    (ρ : Position g→ℝ) (M A : ℝ) {N : ℕ} (Z : Config g N) (π : Equiv.Perm (Fin N)) :
    stopTime g s a ρ M A (fun i=>Z (π i))=stopTime g s a ρ M A Z := by
  classical
  unfold stopTime
  rw [stop_init_perm g hg a M ha ρ Z π]
  split
  · congr 1
    ext r
    have hs (t : ℝ) : survives g s t (fun i=>Z (π i))↔survives g s t Z :=
      FlowProofs.fd_perm_survives g s π t (FlowProofs.liftConfig g Z)
    have hf (t : ℝ) (ht : survives g s t Z) :
        liveFlow g s t (fun i=>Z (π i))=fun i=>liveFlow g s t Z (π i) := by
      funext i
      unfold liveFlow
      rw [FlowProofs.liveLift_eq_liftFlow,FlowProofs.liveLift_eq_liftFlow]
      exact congrArg (fun Y=>project g (Y i)) (FlowProofs.fd_perm_liftFlow g hg s π t (FlowProofs.liftConfig g Z) ht)
    constructor
    · rintro ⟨t,ht,rfl,hsv,he⟩
      refine ⟨t,ht,rfl,(hs t).mp hsv,?_⟩
      rw [hf t ((hs t).mp hsv),stop_event_perm g hg s a ha] at he
      exact he
    · rintro ⟨t,ht,rfl,hsv,he⟩
      refine ⟨t,ht,rfl,(hs t).mpr hsv,?_⟩
      rw [hf t hsv,stop_event_perm g hg s a ha]
      exact he
  · rfl

end ThermalChaos.StopProofs
