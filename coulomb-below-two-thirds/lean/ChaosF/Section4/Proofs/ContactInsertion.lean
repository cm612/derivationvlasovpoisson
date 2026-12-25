module
public import ChaosF.Section4.Proofs.ContactGateEndpoint
public import ChaosF.Section4.Proofs.ContactCatalogue

@[expose] public section
namespace ChaosF.Proofs
open Set Classical S4
set_option backward.isDefEq.respectTransparency false

theorem contact_endpoint_group {ι κ : Type*} [Fintype ι] (U : Finset κ)
    (s : ι→ℝ) (F : ι→κ→ℝ→ℝ) :
    ∑ j : ι,∑ i∈U,F j i (s j) =
      ∑ u∈Finset.univ.image s,∑ i∈U,∑ j∈Finset.univ.filter (fun j=>s j=u),F j i u := by
  classical
  rw [←Finset.sum_fiberwise_of_maps_to
    (s:=Finset.univ) (t:=Finset.univ.image s) (g:=s)
    (fun j _=>Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    (fun j=>∑ i∈U,F j i (s j))]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]

theorem contact_fiber_card_sum {ι : Type*} [Fintype ι] (s : ι→ℝ) :
    ∑ u∈Finset.univ.image s,((Finset.univ.filter fun j=>s j=u).card:ℝ) = Fintype.card ι := by
  classical
  simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum,Nat.cast_one]
  rw [Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=Finset.univ.image s) (g:=s)
    (fun j _=>Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)]
  simp

/-- Insertion charge of a low-speed class. -/
theorem contact_insertion_low {ι κ : Type*} [Fintype ι] (U : Finset κ)
    (s : ι→ℝ) (F : ι→κ→ℝ→ℝ) (G : ℝ)
    (hG : ∀ u∈Finset.univ.image s,∀ i∈U,∑ j∈Finset.univ.filter (fun j=>s j=u),F j i u≤G) :
    ∑ j : ι,∑ i∈U,F j i (s j) ≤ (Finset.univ.image s).card*U.card*G := by
  rw [contact_endpoint_group U s F]
  calc
    _ ≤ ∑ _u∈Finset.univ.image s,∑ _i∈U,G := Finset.sum_le_sum fun u hu=>Finset.sum_le_sum fun i hi=>hG u hu i hi
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- High-speed insertion charge. The bounded test is paid only by the
high-velocity labels; the exponentially small tail pays by the total
number of contact marks rather than the number of windows. -/
theorem contact_insertion_high {ι κ : Type*} [Fintype ι] (U : Finset κ)
    (s : ι→ℝ) (F : ι→κ→ℝ→ℝ) (Fast : ℝ→Finset κ) (G T Cfast : ℝ)
    (hG0 : 0≤G) (hT : 0≤T)
    (hFast : ∀ u∈Finset.univ.image s,(Fast u).card≤Cfast)
    (hG : ∀ u∈Finset.univ.image s,∀ i∈U,∑ j∈Finset.univ.filter (fun j=>s j=u),F j i u≤G)
    (hslow : ∀ u∈Finset.univ.image s,∀ i∈U,i∉Fast u→
      ∀ j : ι,s j=u→F j i u≤T) :
    ∑ j : ι,∑ i∈U,F j i (s j) ≤
      (Finset.univ.image s).card*(G*Cfast)+T*U.card*(Fintype.card ι:ℝ) := by
  classical
  rw [contact_endpoint_group U s F]
  have hbound (u : ℝ) (hu : u∈Finset.univ.image s) :
      ∑ i∈U,∑ j∈Finset.univ.filter (fun j=>s j=u),F j i u≤
      G*Cfast + T*U.card*(Finset.univ.filter (fun j=>s j=u)).card := by
    let S := Finset.univ.filter (fun j=>s j=u)
    have hh (i : κ) (hi : i∈U) : ∑ j∈S,F j i u ≤
        (if i∈Fast u then G else 0)+T*S.card := by
      by_cases h : i∈Fast u
      · simp [h]
        exact (hG u hu i hi).trans (le_add_of_nonneg_right (by positivity))
      · simp [h]
        calc
          _ ≤ ∑ _j∈S,T := Finset.sum_le_sum fun j hj=>hslow u hu i hi h j (Finset.mem_filter.mp hj).2
          _ = _ := by simp [nsmul_eq_mul,mul_comm]
    calc
      _ ≤ ∑ i∈U,((if i∈Fast u then G else 0)+T*S.card) := Finset.sum_le_sum hh
      _ = (U.filter (fun i=>i∈Fast u)).card*G + U.card*(T*S.card) := by
        rw [Finset.sum_add_distrib,←Finset.sum_filter]
        simp [nsmul_eq_mul]
      _ ≤ _ := by
        have hc : ((U.filter (fun i=>i∈Fast u)).card:ℝ)≤Cfast :=
          (by exact_mod_cast Finset.card_le_card (show U.filter (fun i=>i∈Fast u)⊆Fast u from
            fun i hi=>(Finset.mem_filter.mp hi).2) : (_:ℝ)≤_).trans (hFast u hu)
        have hh := mul_le_mul_of_nonneg_right hc hG0
        linarith only [hh]
  calc
    _ ≤ ∑ u∈Finset.univ.image s,(G*Cfast+T*U.card*(Finset.univ.filter (fun j=>s j=u)).card) :=
      Finset.sum_le_sum hbound
    _ = _ := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum (Finset.univ.image s) (fun u=>((Finset.univ.filter (fun j=>s j=u)).card:ℝ)) (T*U.card),
        contact_fiber_card_sum]
      simp [nsmul_eq_mul]

/-- A per-window insertion sum satisfies the uniform envelope bound:
the radius/time tube test applies also at a contact which is exactly on
the initial boundary of its window. -/
theorem contact_gate_insertion_fiber {N n : ℕ} (hN : 1≤N) (hL : 40≤logScale N)
    (hn : (n:ℝ)≤(N:ℝ)^10) (B V₀ V₁ a r M : ℝ) (hr : 0<r) (hM : 1≤M)
    (v₀ : Pos) (hclass : SpeedClass N B V₀ V₁ v₀)
    (s t : Fin n→ℝ) (y : Fin n→Pos) (hwin : ∀ j,s j≤t j ∧ t j-s j≤a)
    (hT : ContactTubes t y a (20*r) M V₀ V₁)
    (u : ℝ) (x v : Pos) :
    ∑ j∈Finset.univ.filter (fun j=>s j=u),contactGateFactor B V₀ V₁ r t y j (u,(x,v)) ≤
      21168*M*logScale N^12 := by
  have h := contact_envelope_sum hN hL hn B V₀ V₁ a r M hr hM v₀ hclass t y hT u x v
    (Finset.univ.filter (fun j=>s j=u)) (fun _=>1) (fun j hj=>⟨by norm_num,le_rfl⟩)
    (by intro j hj _; have h := (Finset.mem_filter.mp hj).2; exact ⟨by linarith [(hwin j).1],by linarith [(hwin j).2]⟩)
  simpa [contactGateFactor,contact_factor,contact_spatial,Finset.mul_sum] using h

end ChaosF.Proofs
