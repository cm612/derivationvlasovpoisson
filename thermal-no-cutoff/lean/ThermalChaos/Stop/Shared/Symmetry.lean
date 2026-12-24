module
public import ThermalChaos.Stop.Shared.MarkLaw
public import ThermalChaos.Infra.Flow.Assembly
public import ThermalChaos.Infra.Torus.SplitIdentity

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem unordered_sum_perm {N : ℕ} (A : Fin N→Fin N→ℝ) (hA : ∀ i j,A i j=A j i)
    (π : Equiv.Perm (Fin N)) :
    (∑ i,∑ j∈Finset.Ioi i,A (π i) (π j))=∑ i,∑ j∈Finset.Ioi i,A i j := by
  have hpair (B : Fin N→Fin N→ℝ) (hB : ∀ i j : Fin N,B i j=B j i) :
      (∑ i,∑ j∈Finset.univ.filter (fun j=>j≠i),B i j)=
      2*(∑ i,∑ j∈Finset.Ioi i,B i j) := by
    rw [FlowProofs.fc_ordered_pairs]
    simp_rw [show ∀ i j,B i j+B j i=2*B i j from fun i j=>by rw [←hB i j];ring,←Finset.mul_sum]
  have hsum : (∑ i,∑ j∈Finset.univ.filter (fun j=>j≠i),A (π i) (π j))=
      ∑ i,∑ j∈Finset.univ.filter (fun j=>j≠i),A i j := by
    apply Fintype.sum_equiv π
    intro i
    simp only [Finset.sum_filter]
    apply Fintype.sum_equiv π
    intro j
    simp only [ne_eq,Equiv.apply_eq_iff_eq]
  rw [hpair _ (fun i j=>hA (π i) (π j)),hpair _ hA] at hsum
  linarith

theorem Bkernel_perm {α : Type*} [MeasurableSpace α] (ν : Measure α) (h : α→α→ℝ)
    (hh : ∀ x y,h x y=h y x) (N : ℕ) (X : Fin N→α) (π : Equiv.Perm (Fin N)) :
    Bkernel ν h N (fun i=>X (π i))=Bkernel ν h N X := by
  unfold Bkernel
  congr 1
  apply unordered_sum_perm (fun i j=>centered ν h (X i) (X j)) _ π
  intro i j
  unfold centered
  rw [hh (X i) (X j)]
  ring

theorem rowSum_perm (g : Geometry) (a : ℝ) {N : ℕ} (X : Fin N→Position g)
    (π : Equiv.Perm (Fin N)) (i : Fin N) :
    rowSum g a (fun j=>X (π j)) i=rowSum g a X (π i) := by
  unfold rowSum
  congr 1
  simp only [Finset.sum_filter]
  exact Fintype.sum_equiv π _ _ fun j=>by simp only [ne_eq,Equiv.apply_eq_iff_eq]

theorem Rval_perm (g : Geometry) (a : ℝ) {N : ℕ} (X : Fin N→Position g)
    (π : Equiv.Perm (Fin N)) :
    Rval g a (fun j=>X (π j))=Rval g a X := by
  unfold Rval
  simp_rw [rowSum_perm]
  change sSup (range (fun i=>rowSum g a X (π i)))=sSup (range (rowSum g a X))
  congr 1
  ext r
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨π i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨π.symm i,by simp⟩

theorem Pfun_perm_of (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g→ℝ)
    {N : ℕ} (X : Fin N→Position g) (π : Equiv.Perm (Fin N))
    (he : ∀ z,hKernel g a N (-z)=hKernel g a N z) :
    Pfun g s β a ρ (fun j=>X (π j))=Pfun g s β a ρ X := by
  have hD : Dval g a ρ (fun j=>X (π j))=Dval g a ρ X := by
    unfold Dval
    apply Bkernel_perm
    intro x y
    rw [←neg_sub,he]
  unfold Pfun
  rw [Rval_perm,hD]

theorem markLawOn_prefix {N : ℕ} (g : Geometry) (C : ℝ) (ρ : Position g→ℝ)
    (hρ : probabilityDensity g C ρ) (S : Finset (Fin N)) (x : Fin N→Position g)
    (f : (Fin N→Position g)→ℝ≥0∞) (hf : Measurable f)
    (hsym : ∀ (π : Equiv.Perm (Fin N)) X,f (fun j=>X (π j))=f X) :
    ∃ x' : Fin N→Position g, ∫⁻ X,f X ∂markLawOn g ρ S x =
      ∫⁻ X,f X ∂markedLaw g ρ S.card x' := by
  classical
  letI := EquilibriumProofs.mu_probability_proof g C ρ hρ
  let P := Finset.univ.filter (fun i : Fin N=>(i:ℕ)<S.card)
  have hP : P.card=S.card := by
    unfold P
    rw [Fin.card_filter_val_lt,min_eq_right (by simpa using Finset.card_le_univ S)]
  let e := Finset.equivOfCardEq hP
  let π := e.extendSubtype
  have hπ (i : Fin N) : π i∈S ↔ (i:ℕ)<S.card := by
    have he : π i∈S ↔ i∈P := ⟨fun h=>by_contra fun hn=>e.extendSubtype_not_mem i hn h,
      fun h=>e.extendSubtype_mem i h⟩
    simpa [P] using he
  let μ := fun i : Fin N=>if i∈S then Measure.dirac (x i) else mu g ρ
  letI : ∀ i : Fin N,IsProbabilityMeasure (μ i) := fun i=>by unfold μ;split <;> infer_instance
  have hm := measurePreserving_piCongrLeft (α:=fun _ : Fin N=>Position g) μ π
  have hmeasure : (Measure.pi fun i=>μ (π i))=markedLaw g ρ S.card (fun j=>x (π j)) := by
    unfold markedLaw
    congr 1
    funext i
    simp only [μ,hπ]
  rw [hmeasure] at hm
  refine ⟨fun j=>x (π j),?_⟩
  change (∫⁻ X,f X ∂Measure.pi μ)=_
  rw [←hm.lintegral_comp' hf.aemeasurable]
  apply lintegral_congr
  intro X
  have heq : (MeasurableEquiv.piCongrLeft (fun _ : Fin N=>Position g) π) X = (fun j=>X (π.symm j)) := by
    funext j
    simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
  rw [heq,hsym]

end ThermalChaos.StopProofs
