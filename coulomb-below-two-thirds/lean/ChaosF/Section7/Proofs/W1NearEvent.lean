module
public import ChaosF.Section7.Proofs.W1NearCatalogue
public import ChaosF.Section7.Proofs.W1NearTreeClass
public import ChaosF.Section7.Proofs.W1NearTripleClass
public import ChaosF.Section7.Proofs.W1NearClasses
public import ChaosF.Section7.Proofs.W1NearGridSize

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical

/-- All per-class tests on a common retained catalogue. For configurations
outside the exceptional labels the past edge is still on S₀. -/
structure W1NearEvent {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (K : ℕ) (s κ A : ℝ) (O : Finset (Fin N)) : Prop where
  cat : ∀ e f : W1NearIndex K,∀ W : arr_Window,W.Valid F N→
    let y := w1NearY N K e
    let u := w1NearU N K e
    let v := w1NearV F L K f
    let w := w1NearW F L K f
    (((Finset.univ\O).filter fun i=>arr_Window.Bounded N (Z i) ∧ W.Hit F.E (L.I.from' back) y u (Z i)).card:ℝ)≤
      A*(1+N*arr_tube_vol N y u) ∧
    ∀ k : ℕ,∀ M : Fin k→Fin 2→Fin N,Function.Injective (Function.uncurry M)→
      (∀ j,arr_Window.Bounded N (Z (M j 0)) ∧ W.Hit F.E (L.I.from' back) y u (Z (M j 0)) ∧
        w1NearPast F (L.I.from' back) s (s+L.I.h) v w (Z (M j 0)) (Z (M j 1)) ∧ ∀ i,M j i∉O)→
      (k:ℝ)≤A*(1+(N:ℝ)^2*arr_tube_vol N y u*L.I.h*v^2*(w*min 1 (w^3)))
  tree : ∀ e f : W1NearIndex K,∀ c : Fin 4,c=0∨c=2→
    ∀ z∈shells F.E N,∀ S : Finset (Fin 4→Fin N),
    (∀ x∈S,∀ i,x i∉O)→
    (∀ x∈S,Function.Injective x ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (x 0) (x 1) ∧
      w1NearTreeQ F N (L.I.from' back) s (s+L.I.h) (w1NearY N K e) (w1NearU N K e) (w1NearV F L K f) (w1NearW F L K f) c (fun k=>Z (x k)))→
    ∀ D : ℕ,(∀ k,(S.filter fun x=>∃ i,x i=k).card≤D)→
    (S.card:ℝ)≤A*((N:ℝ)^4*(scTau N*z^2)*
        (scTau N*(w1NearY N K e)^2*(w1NearU N K e*min 1 (w1NearU N K e^3)))*
        (L.I.h*(w1NearV F L K f)^2*(w1NearW F L K f*min 1 (w1NearW F L K f^3))))*D
  triple : ∀ f : W1NearIndex K,∀ z∈shells F.E N,∀ S : Finset (Fin 3→Fin N),
    (∀ x∈S,∀ i,x i∉O)→
    (∀ x∈S,Function.Injective x ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (x 0) (x 1) ∧
      w1NearTripleQ F N (L.I.from' back) s (s+L.I.h) (w1NearV F L K f) (w1NearW F L K f) (fun k=>Z (x k)))→
    ∀ D : ℕ,(∀ k,(S.filter fun x=>∃ i,x i=k).card≤D)→
    (S.card:ℝ)≤A*((N:ℝ)^3*(scTau N*z^2)*
        (L.I.h*(w1NearV F L K f)^2*(w1NearW F L K f*min 1 (w1NearW F L K f^3))))*D

end ChaosF.Proofs
