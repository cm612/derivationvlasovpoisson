module

public import RieszChaos.ProofsB.Cut.TripleIndex

@[expose] public section
namespace RieszChaos.ProofsB
open Finset

def cut_six_slots {N : ℕ} (p : CutTripleIndex N × CutTripleIndex N) : Fin 6 → Fin N :=
  ![p.1.i,p.1.j,p.1.k,p.2.i,p.2.j,p.2.k]

def cut_six_count {N : ℕ} (p : CutTripleIndex N × CutTripleIndex N) :=
  (univ.image (cut_six_slots p)).card

/-- Uniform number of pairs of triples having exactly k distinct labels.
They may have any orientation or repeated predicted edge. -/
theorem cut_triple_count {N k : ℕ} (s : Finset (CutTripleIndex N × CutTripleIndex N))
    (h : ∀ p ∈ s, cut_six_count p = k) : s.card ≤ N^k * k^6 := by
  refine cut_label_count s cut_six_slots ?_ h
  rintro ⟨⟨a,b,c,h₁,h₂⟩,⟨d,e,f,h₃,h₄⟩⟩ ⟨⟨a',b',c',_,_⟩,⟨d',e',f',_,_⟩⟩ heq
  have ha : a = a' := congrFun heq 0
  have hb : b = b' := congrFun heq 1
  have hc : c = c' := congrFun heq 2
  have hd : d = d' := congrFun heq 3
  have he : e = e' := congrFun heq 4
  have hf : f = f' := congrFun heq 5
  subst a' b' c' d' e' f'
  rfl

end RieszChaos.ProofsB
