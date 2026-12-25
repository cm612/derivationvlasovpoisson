module
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open Finset Set

/-- Choose a maximal separated subset of the actual bad receivers,
without any measurable choice of the selected set. -/
theorem light_max_separated {ι V : Type*} [SeminormedAddCommGroup V]
    (pos : ι→V) (Bad : Finset ι) (r : ℝ) (hr : 0 ≤ r) :
    ∃ M ⊆ Bad,
      (∀ i∈M,∀ j∈M,i ≠ j → r < ‖pos i-pos j‖) ∧
      (∀ i∈Bad,∃ j∈M,‖pos i-pos j‖ ≤ r) := by
  classical
  let Sep (A : Finset ι) : Prop := ∀ i∈A,∀ j∈A,i ≠ j → r < ‖pos i-pos j‖
  letI : DecidablePred Sep := Classical.decPred _
  let P := Bad.powerset.filter Sep
  have hP : (∅ : Finset ι)∈P := by simp [P,Sep]
  obtain ⟨M,hMP,hmax⟩ := Finset.exists_max_image P Finset.card ⟨∅,hP⟩
  have hMsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hMP).1
  have hMsep := (Finset.mem_filter.mp hMP).2
  refine ⟨M,hMsub,hMsep,?_⟩
  intro i hi
  by_contra! hc
  have hiM : i∉M := by intro h; have he := hc i h; simp at he; linarith
  have hh : insert i M∈P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi hMsub),?_⟩
    intro a ha b hb hab
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    · exact (hab rfl).elim
    · exact hc b hb
    · rw [norm_sub_rev]; exact hc a ha
    · exact hMsep a ha b hb hab
  have h := hmax (insert i M) hh
  rw [Finset.card_insert_of_notMem hiM] at h
  omega

/-- A separated family can meet each sampled path ball at most once.
This bound is deterministic and does not use an absolute velocity cap
on the fast sources. -/
theorem light_separated_incidence {ι V : Type*} [SeminormedAddCommGroup V]
    (pos : ι→V) (M : Finset ι) (C : Finset V) (r : ℝ)
    (hsep : ∀ i∈M,∀ j∈M,i ≠ j → 2*r < ‖pos i-pos j‖)
    (hc : ∀ i∈M,∃ x∈C,‖pos i-x‖ ≤ r) :
    M.card ≤ C.card := by
  classical
  let f (i : ι) := if hi : i∈M then Classical.choose (hc i hi) else 0
  have hf (i : ι) (hi : i∈M) : f i∈C ∧ ‖pos i-f i‖≤r := by
    simp only [f,dite_eq_left hi]
    exact Classical.choose_spec (hc i hi)
  apply Finset.card_le_card_of_injOn f (fun i hi=>(hf i hi).1)
  intro i hi j hj hij
  by_contra hne
  have h := hsep i hi j hj hne
  have hii := (hf i hi).2
  have hjj := (hf j hj).2
  rw [←hij] at hjj
  have he : pos i-pos j=(pos i-f i)+(f i-pos j) := by abel
  rw [he] at h
  have hsum := norm_add_le (pos i-f i) (f i-pos j)
  rw [norm_sub_rev (f i)] at hsum
  linarith

/-- Count fast-source incidences in two directions. Each bad receiver
has at least m incident fast sources, each of which has only its own
finite arclength cover budget. The selected cover has cardinal at most
the total arclength budget divided by m. -/
theorem light_fast_incidence_cover {ι κ V : Type*} [SeminormedAddCommGroup V]
    (pos : ι→V) (Bad : Finset ι) (F : Finset κ) (C : κ→Finset V)
    (rel : ι→κ→Prop) [∀ i j,Decidable (rel i j)]
    (r m : ℝ) (hr : 0 ≤ r) (hm : 0 < m)
    (hrow : ∀ i∈Bad,m ≤ ((F.filter (rel i)).card:ℝ))
    (hpath : ∀ i∈Bad,∀ j∈F,rel i j→∃ x∈C j,‖pos i-x‖≤r) :
    ∃ M ⊆ Bad,(M.card:ℝ) ≤ (∑ j∈F,((C j).card:ℝ))/m ∧
      (∀ i∈Bad,∃ j∈M,‖pos i-pos j‖≤2*r) := by
  classical
  obtain ⟨M,hM,hsep,hcov⟩ := light_max_separated pos Bad (2*r) (by positivity)
  refine ⟨M,hM,?_,hcov⟩
  apply (le_div_iff₀ hm).2
  have hcol (j : κ) (hj : j∈F) : ((M.filter (fun i=>rel i j)).card:ℝ) ≤ (C j).card := by
    exact_mod_cast light_separated_incidence pos (M.filter (fun i=>rel i j)) (C j) r
      (fun i hi k hk hik=>hsep i (mem_filter.mp hi).1 k (mem_filter.mp hk).1 hik)
      (fun i hi=>hpath i (hM (mem_filter.mp hi).1) j hj (mem_filter.mp hi).2)
  calc
    (M.card:ℝ)*m = ∑ i∈M,m := by simp
    _ ≤ ∑ i∈M,((F.filter (rel i)).card:ℝ) :=
      sum_le_sum fun i hi=>hrow i (hM hi)
    _ = ∑ j∈F,((M.filter (fun i=>rel i j)).card:ℝ) := by
      simp only [←Finset.sum_boole]
      exact Finset.sum_comm
    _ ≤ _ := sum_le_sum hcol

/-- Apply the path-incidence budget to a whole sum of fast-source
shell forces, uniformly over all times in the nominal interval.
The only deterministic input is the individual path cover. -/
theorem light_fast_row_cover {ι κ V U : Type*} [SeminormedAddCommGroup V]
    (pos : ι→V) (S : Finset ι) (F : Finset κ) (C : κ→Finset V)
    (J : Set U) (A : ι→U→κ→V) (r B b : ℝ)
    (hr : 0 ≤ r) (hB : 0 < B) (hb : 0 < b)
    (hcap : ∀ i∈S,∀ u∈J,∀ j∈F,‖A i u j‖≤b)
    (hpath : ∀ i∈S,∀ j∈F,(∃ u∈J,A i u j≠0)→∃ x∈C j,‖pos i-x‖≤r) :
    ∃ M ⊆ S,(M.card:ℝ) ≤ (∑ j∈F,((C j).card:ℝ))*b/B ∧
      ∀ i∈S,(∀ k∈M,2*r < ‖pos i-pos k‖)→∀ u∈J,‖∑ j∈F,A i u j‖≤B := by
  classical
  let Bad := S.filter (fun i=>∃ u∈J,B < ‖∑ j∈F,A i u j‖)
  let rel (i : ι) (j : κ) := ∃ u∈J,A i u j≠0
  letI : ∀ i j,Decidable (rel i j) := fun _ _=>Classical.propDecidable _
  have hrow (i : ι) (hi : i∈Bad) : B/b ≤ ((F.filter (rel i)).card:ℝ) := by
    obtain ⟨hiS,u,hu,hbig⟩ := mem_filter.mp hi
    apply (div_le_iff₀ hb).2
    have h := norm_sum_le F (fun j=>A i u j)
    have hsum : ∑ j∈F,‖A i u j‖ ≤ ∑ j∈F.filter (rel i),b := by
      rw [Finset.sum_filter]
      apply sum_le_sum
      intro j hj
      by_cases he : rel i j
      · rw [if_pos he]; exact hcap i hiS u hu j hj
      · rw [if_neg he]
        have he' : A i u j=0 := by by_contra hne; exact he ⟨u,hu,hne⟩
        rw [he',norm_zero]
    have hf : ∑ j∈F.filter (rel i),b = ((F.filter (rel i)).card:ℝ)*b := by simp
    rw [hf] at hsum
    exact hbig.le.trans (h.trans hsum)
  obtain ⟨M,hM,hcard,hcov⟩ := light_fast_incidence_cover pos Bad F C rel r (B/b) hr
    (div_pos hB hb) hrow (fun i hi j hj he=>hpath i (mem_filter.mp hi).1 j hj he)
  refine ⟨M,hM.trans (filter_subset _ _),hcard.trans_eq (by rw [div_div_eq_mul_div]),?_⟩
  intro i hi hfar u hu
  by_contra! hbig
  have hiBad : i∈Bad := mem_filter.mpr ⟨hi,u,hu,hbig⟩
  obtain ⟨j,hj,hclose⟩ := hcov i hiBad
  exact not_lt_of_ge hclose (hfar j hj)

end ChaosF.Proofs
