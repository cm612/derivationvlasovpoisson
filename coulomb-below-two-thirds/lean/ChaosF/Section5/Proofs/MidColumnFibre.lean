module
public import ChaosF.Section5.Proofs.MidFibreFinite

@[expose] public section
namespace ChaosF.Proofs
open Finset Set MeasureTheory Classical
open scoped ENNReal

noncomputable def midColumnTotal {α : Type} {N : ℕ} (F : (Fin N→α)→α→ℝ)
    (S : Finset (Fin N)) (c : Fin N→Bool) (w : Fin N→α) : ℝ :=
  ∑ j∈S.filter (fun j=>c j=false),F w (w j)

/-- The general fixed-colour conditional test. The witness fibre is
used only to freeze the true-colour marks and derive the column law;
the tested event remains measurable on the full product space.
This allows a signed or a relative-mean positive test to be supplied
without repeating the fibre transport. -/
theorem mid_column_fibre {α : Type} [MeasurableSpace α] {N : ℕ}
    (μ : Measure α) [IsProbabilityMeasure μ]
    (F : (Fin N→α)→α→ℝ) (S : Finset (Fin N)) (c : Fin N→Bool)
    (Geom : Set (Fin N→α)) (hGeom : MeasurableSet Geom)
    (hF : Measurable (Function.uncurry F))
    (hcongr : ∀ w w', (∀ i,c i=true→w i=w' i)→∀ y,F w y=F w' y)
    (B : ℝ) (P : Set ℝ) (hP : MeasurableSet P) (q : ℝ≥0∞)
    (hcap : ∀ w∈Geom,∀ j∈S,c j=false→|F w (w j)|≤B)
    (htest : ∀ w∈Geom,∀ (ι : Type) [Fintype ι] (J : ι→Fin N),
      Function.Injective J→(∀ j,c (J j)=false)→
      (Measure.pi (fun _ : ι=>μ)) {x | (∀ j,|(if J j∈S then F w (x j) else 0)|≤B) ∧
        (∑ j,if J j∈S then F w (x j) else 0)∈P}≤q)
    (hB : 0≤B) :
    (Measure.pi (fun _ : Fin N=>μ)) {w | w∈Geom ∧ midColumnTotal F S c w∈P}≤q := by
  let I := univ.filter (fun i : Fin N=>c i=false)
  let E := {w | w∈Geom ∧ midColumnTotal F S c w∈P}
  have htot : Measurable (midColumnTotal F S c) := by
    unfold midColumnTotal
    exact Finset.measurable_sum _ (fun j _=>hF.comp (measurable_id.prodMk (measurable_pi_apply j)))
  have hE : MeasurableSet E := hGeom.inter (htot hP)
  apply mid_fibre_measure μ I E hE
  intro e y
  have hI (i : Fin N) : i∈I↔c i=false := by simp [I]
  have hfresh (x : {i // i∈I}→α) (j : {i // i∈I}) : e.symm (x,y) j.1=x j := by simp [e,j.2]
  have hfixed (x x₀ : {i // i∈I}→α) (i : Fin N) (hi : c i=true) : e.symm (x,y) i=e.symm (x₀,y) i := by
    have hi' : i∉I := by rw [hI]; simp [hi]
    simp [e,hi']
  by_cases hex : ∃ x₀ : {i // i∈I}→α,e.symm (x₀,y)∈Geom
  · obtain ⟨x₀,hx₀⟩ := hex
    let w₀ := e.symm (x₀,y)
    let X := fun j : {i // i∈I}=>fun z : α=>if j.1∈S then F w₀ z else 0
    have hs (x : {i // i∈I}→α) (j : {i // i∈I}) :
      X j (x j)=if j.1∈S then F (e.symm (x,y)) (e.symm (x,y) j.1) else 0 := by
      unfold X; rw [hfresh]
      rw [hcongr (e.symm (x,y)) w₀ (fun i hi=>hfixed x x₀ i hi)]
    have hsub : ((fun x=>e.symm (x,y)) ⁻¹' E)⊆{x | (∀ j,|X j (x j)|≤B) ∧ (∑ j,X j (x j))∈P} := by
      intro x hx
      change e.symm (x,y)∈Geom ∧ midColumnTotal F S c (e.symm (x,y))∈P at hx
      refine ⟨?_,?_⟩
      · intro j; rw [hs]
        by_cases hj : j.1∈S
        · rw [if_pos hj]; exact hcap _ hx.1 _ hj ((hI _).1 j.2)
        · simp [hj,hB]
      · have heq : (∑ j : {i // i∈I},X j (x j))=midColumnTotal F S c (e.symm (x,y)) := by
          simp_rw [hs]
          let f : Fin N→ℝ := fun j=>if j∈S then F (e.symm (x,y)) (e.symm (x,y) j) else 0
          change (∑ j : {i // i∈I},f j.1)=_
          rw [Finset.sum_coe_sort I]
          unfold f
          rw [←sum_filter]
          unfold midColumnTotal
          congr 1
          ext j
          simp [I,and_comm]
        rw [heq]; exact hx.2
    exact (measure_mono hsub).trans (htest w₀ hx₀ _ Subtype.val Subtype.val_injective (fun j=>(hI _).1 j.2))
  · have he : ((fun x=>e.symm (x,y)) ⁻¹' E)=∅ := by
      ext x; simp only [Set.mem_preimage,mem_empty_iff_false,iff_false]
      intro hx
      exact hex ⟨x,hx.1⟩
    rw [he,measure_empty]
    exact zero_le

end ChaosF.Proofs
