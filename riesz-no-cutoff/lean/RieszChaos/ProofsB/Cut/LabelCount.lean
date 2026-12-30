module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace RieszChaos.ProofsB
open Finset

/-- Encode a coincidence pattern by its k labels and one index per slot.
The factor k^r does not depend on the number of particles. -/
theorem cut_label_count {ι : Type*} {r N k : ℕ} (s : Finset ι)
    (labels : ι → Fin r → Fin N) (hinj : Function.Injective labels)
    (hcard : ∀ a ∈ s, (univ.image (labels a)).card = k) :
    s.card ≤ N^k * k^r := by
  classical
  let enc (a : ↥s) := (univ.image (labels a.val)).orderIsoOfFin (hcard a.val a.property)
  let code (a : ↥s) : (Fin k → Fin N) × (Fin r → Fin k) :=
    (fun i => (enc a i).val, fun j =>
      (enc a).symm ⟨labels a.val j, mem_image_of_mem _ (mem_univ j)⟩)
  let read (x : (Fin k → Fin N) × (Fin r → Fin k)) := x.1 ∘ x.2
  have hr (a : ↥s) : read (code a) = labels a.val := by
    funext j
    simp only [read, code, Function.comp_apply, OrderIso.apply_symm_apply]
  have hc : Function.Injective code := by
    intro a b h
    apply Subtype.ext
    exact hinj ((hr a).symm.trans ((congrArg read h).trans (hr b)))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code hc

end RieszChaos.ProofsB
