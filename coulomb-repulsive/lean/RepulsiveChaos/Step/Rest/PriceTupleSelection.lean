module
public import RepulsiveChaos.Step.Rest.PreGeometryRemoval
public import RepulsiveChaos.Infra.Product

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Pointwise form of the checked disjoint tuple test. -/
def TupleBudget {ι : Type*} [Fintype ι] {N : ℕ} (support : ι → Finset (Fin N))
    (v : ι → ℝ) (m : ℝ) (n d : ℕ) : Prop :=
  ∀ w : ι → ℝ, (∀ a,0≤w a ∧ w a≤1) → ∀ J : ℝ,0≤J →
    (∀ i,(∑ a∈Finset.univ.filter (fun a => i∈support a),w a*v a)≤J) →
      (∑ a,w a*v a)≤2*Real.exp 1*m+2*(n:ℝ)*d*J

theorem tuple_budget_subset {ι : Type*} [Fintype ι] {N : ℕ}
    (support : ι → Finset (Fin N)) (v : ι → ℝ) (m : ℝ) (n d : ℕ)
    (h : TupleBudget support v m n d) (A : Finset ι) (J : ℝ) (hJ : 0≤J)
    (hrow : ∀ i,(∑ a∈A.filter (fun a => i∈support a),v a)≤J) :
    (∑ a∈A,v a)≤2*Real.exp 1*m+2*(n:ℝ)*d*J := by
  let w : ι → ℝ := fun a => if a∈A then 1 else 0
  have hw : ∀ a,0≤w a ∧ w a≤1 := by intro a;unfold w;split_ifs <;> norm_num
  have hrow' (i : Fin N) : (∑ a∈Finset.univ.filter (fun a => i∈support a),w a*v a)≤J := by
    have he : (∑ a∈Finset.univ.filter (fun a => i∈support a),w a*v a) =
      ∑ a∈A.filter (fun a => i∈support a),v a := by
      rw [Finset.sum_filter]
      calc
        _ = ∑ a : ι,if a∈A ∧ i∈support a then v a else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : a∈A <;> by_cases hi : i∈support a <;> simp [w,ha,hi]
        _ = _ := by
          rw [← Finset.sum_filter]
          congr 1
          ext a; simp
    rw [he];exact hrow i
  have he : (∑ a,w a*v a)=∑ a∈A,v a := by
    calc
      _ = ∑ a : ι,if a∈A then v a else 0 := by
        apply Finset.sum_congr rfl; intro a _; by_cases ha : a∈A <;> simp [w,ha]
      _ = _ := by rw [← Finset.sum_filter];simp
  rw [← he]
  exact h w hw J hJ hrow'

/-- A maximal list of bad tuples with distinct components. Every bad tuple's
component is represented, and supports of the selected witnesses are
pairwise disjoint. -/
theorem select_bad_components {ι : Type*} [Fintype ι] {N : ℕ}
    (rel : Fin N → Fin N → Prop) (hrel : Equivalence rel)
    (anchor : ι → Fin N) (A : Finset ι) :
    ∃ W : Finset ι, W⊆A ∧ (∀ a∈W,∀ b∈W,a≠b → ¬rel (anchor a) (anchor b)) ∧
      ∀ a∈A,∃ b∈W,rel (anchor a) (anchor b) := by
  let F := A.powerset.filter (fun W => ∀ a∈W,∀ b∈W,a≠b → ¬rel (anchor a) (anchor b))
  have hne : F.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),by simp⟩⟩
  obtain ⟨W,hW,hmax⟩ := Finset.exists_max_image F Finset.card hne
  have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1
  have hsep := (Finset.mem_filter.mp hW).2
  refine ⟨W,hsub,hsep,?_⟩
  intro a ha
  by_contra! hn
  have hnot : a∉W := fun h => hn a h (hrel.refl _)
  have hins : insert a W∈F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨ha,hsub⟩),?_⟩
    intro b hb c hc hbc
    by_cases hba : b=a
    · subst b
      exact hn c ((Finset.mem_insert.mp hc).resolve_left (Ne.symm hbc))
    · have hbW := (Finset.mem_insert.mp hb).resolve_left hba
      by_cases hca : c=a
      · subst c
        exact fun h => hn b hbW (hrel.symm h)
      · exact hsep b hbW c ((Finset.mem_insert.mp hc).resolve_left hca) hbc
  have hcard := hmax _ hins
  rw [Finset.card_insert_of_notMem hnot] at hcard
  omega

/-- Deterministic selection step for GT7. A single bad tuple per physical
component is sufficient for the deletion estimate; the surviving tuple
price is bounded using the per-label multiplicity and its threshold.
This is uniform in the adaptively chosen actual bins and components. -/
theorem tuple_price_select {ι : Type*} [Fintype ι] {N : ℕ} (s : PhysicalStep N)
    (S : Finset (Fin N)) (Cgeom : ℝ) (Kgeom : ℕ) (hC : 0≤Cgeom)
    (hS : SmallStepPreGeometry s S Cgeom Kgeom) (hL : 0≤logScale N)
    (A : Finset ι) (support : ι → Finset (Fin N)) (anchor : ι → Fin N)
    (v b : ι → ℝ) (mV mB thresh mult : ℝ) (n d : ℕ)
    (hthresh : 0≤thresh) (hmult : 0≤mult)
    (hv : ∀ a,0≤v a) (hb : ∀ a,0≤b a ∧ b a≤1)
    (hanchor : ∀ a∈A,anchor a∈support a)
    (hsupp : ∀ a∈A,support a⊆S)
    (hcomp : ∀ a∈A,∀ i∈support a,
      sameComponent (physical s) s.a s.b (stepSide s.tuning N) (anchor a) i)
    (hcount : ∀ i,((A.filter (fun a => i∈support a)).card:ℝ)≤mult)
    (hflag : ∀ a∈A,thresh<v a → b a=1)
    (hTestV : TupleBudget support v mV n d) (hTestB : TupleBudget support b mB n d) :
    ∃ S' : Finset (Fin N), S'⊆S ∧ WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S' ∧
      ((S.card-S'.card:ℕ):ℝ)≤Cgeom*logScale N*(2*Real.exp 1*mB+2*(n:ℝ)*d) ∧
      (∀ a∈A,support a⊆S' → v a≤thresh ∧ b a<1) ∧
      (∑ a∈A.filter (fun a => support a⊆S'),v a)≤2*Real.exp 1*mV+2*(n:ℝ)*d*(mult*thresh) := by
  let rel := sameComponent (physical s) s.a s.b (stepSide s.tuning N)
  have hrel := sameComponent_equiv (physical s) s.a s.b (stepSide s.tuning N)
  let Bad := A.filter (fun a => 1≤b a)
  obtain ⟨W,hW,hsep,hcover⟩ := select_bad_components rel hrel anchor Bad
  have hWA : W⊆A := hW.trans (Finset.filter_subset _ _)
  have hWrow (i : Fin N) : (∑ a∈W.filter (fun a => i∈support a),b a)≤1 := by
    let V := W.filter (fun a => i∈support a)
    have hc : V.card≤1 := Finset.card_le_one.mpr fun a ha c hc => by
      by_contra hne
      have haW := (Finset.mem_filter.mp ha).1
      have hcW := (Finset.mem_filter.mp hc).1
      exact hsep a haW c hcW hne (hrel.trans
        (hcomp a (hWA haW) i (Finset.mem_filter.mp ha).2)
        (hrel.symm (hcomp c (hWA hcW) i (Finset.mem_filter.mp hc).2)))
    calc
      _ ≤ ∑ a∈V,(1:ℝ) := Finset.sum_le_sum fun a _ => (hb a).2
      _ = V.card := by simp
      _ ≤ _ := by exact_mod_cast hc
  have hWcount : (W.card:ℝ)≤2*Real.exp 1*mB+2*(n:ℝ)*d := by
    have h := tuple_budget_subset support b mB n d hTestB W 1 zero_le_one hWrow
    have he : (∑ a∈W,b a)=(W.card:ℝ) := by
      calc
        _ = ∑ a∈W,(1:ℝ) := Finset.sum_congr rfl fun a ha => le_antisymm (hb a).2 (Finset.mem_filter.mp (hW ha)).2
        _ = _ := by simp
    rw [he,mul_one] at h
    exact h
  let R := W.image anchor
  obtain ⟨S',hsub,hdis,hwhole,hdel⟩ := remove_components_pregeometry s S R Cgeom Kgeom hS (mul_nonneg hC hL)
  have hgood (a : ι) (ha : a∈A) (hs : support a⊆S') : v a≤thresh ∧ b a<1 := by
    have hbad : b a<1 := by
      by_contra! hb'
      obtain ⟨z,hz,haz⟩ := hcover a (Finset.mem_filter.mpr ⟨ha,hb'⟩)
      have hza : anchor z∈S' := hwhole (anchor a) (hs (hanchor a ha)) (anchor z) haz
      exact Finset.disjoint_left.mp hdis hza (Finset.mem_image.mpr ⟨z,hz,rfl⟩)
    exact ⟨le_of_not_gt fun hh => (not_le_of_gt hbad) (by rw [hflag a ha hh]),hbad⟩
  refine ⟨S',hsub,hwhole,?_,hgood,?_⟩
  · have hc : (R.card:ℝ)≤W.card := by exact_mod_cast Finset.card_image_le
    exact hdel.trans (mul_le_mul_of_nonneg_left (hc.trans hWcount) (mul_nonneg hC hL))
  · apply tuple_budget_subset support v mV n d hTestV _ (mult*thresh) (mul_nonneg hmult hthresh)
    intro i
    let B := (A.filter (fun a => support a⊆S')).filter (fun a => i∈support a)
    have hsubB : B⊆A.filter (fun a => i∈support a) := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1,(Finset.mem_filter.mp ha).2⟩
    calc
      _ ≤ ∑ a∈B,thresh := by
        exact Finset.sum_le_sum fun a ha =>
          (hgood a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1 (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2).1
      _ = (B.card:ℝ)*thresh := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((by exact_mod_cast Finset.card_le_card hsubB : (B.card:ℝ)≤(A.filter (fun a => i∈support a)).card).trans (hcount i)) hthresh

end RepulsiveChaos.StepRest
