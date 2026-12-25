module
public import ChaosF.Section4.Proofs.ContactBlockTube

@[expose] public section
namespace ChaosF.Proofs
open Set Classical S4
set_option backward.isDefEq.respectTransparency false

/-- Selected marks on different steps may reuse their physical label.
Within each step the marks have distinct retained labels. Only three
steps can meet a short block-contact tube. -/
theorem contact_block_tubes_from_steps {N n : ℕ}
    (Zs : ℕ→Config N) (Del : ℕ→Finset (Fin N))
    (h H r a M V₀ V₁ : ℝ) (hh : 0<h) (hh1 : h≤1) (ha : 0≤a) (hah : a≤h)
    (hr : 0≤r) (hM : 0≤M) (hV : V₁≤2*(N:ℝ)^3)
    (hbox : ∀ j i,‖(Zs j i).1‖≤(N:ℝ)^3)
    (hbox' : h*logScale N^2+20*r+a*(2*(N:ℝ)^3)≤(N:ℝ)^3)
    (hlen : ∀ v : Pos,V₀≤‖v‖→‖v‖≤V₁→a≤10*H*logScale N^2/(logScale N^2+‖v‖))
    (hTube : ∀ j,∀ x v : Pos,‖x‖≤2*(N:ℝ)^3 → ‖v‖≤2*(N:ℝ)^3 →
      ∀ u₀∈Icc (-1:ℝ) 1,∀ l∈Icc 0 (10*H*logScale N^2/(logScale N^2+‖v‖)),
      (((Del j)ᶜ.filter fun i=>‖(Zs j i).2‖≤logScale N^2 ∧
        ∃ u∈Icc u₀ (u₀+l),‖x+(u-u₀)•v-((Zs j i).1+u•(Zs j i).2)‖≤20*r).card:ℝ)≤M)
    (j : Fin n→ℕ) (i : Fin n→Fin N) (hinj : Function.Injective (fun k=>(j k,i k)))
    (τ : Fin n→ℝ) (ht : ∀ k,τ k∈Icc 0 h)
    (hslow : ∀ k,i k∉Del (j k) ∧ ‖(Zs (j k) (i k)).2‖≤logScale N^2) :
    ContactTubes (fun k=>(j k:ℝ)*h+τ k)
      (fun k=>(Zs (j k) (i k)).1+τ k•(Zs (j k) (i k)).2) a (20*r) (3*M) V₀ V₁ := by
  let t := fun k=>(j k:ℝ)*h+τ k
  let y := fun k=>(Zs (j k) (i k)).1+τ k•(Zs (j k) (i k)).2
  intro u x v hv₀ hv₁
  let S := Finset.univ.filter (fun k=>t k∈Icc u (u+a) ∧ ‖x+(t k-u)•v-y k‖≤20*r)
  change (S.card:ℝ)≤3*M
  apply contact_grid_window_bound S j t h a u M hh hah hM
  · intro k hk; unfold t; constructor
    · linarith [(ht k).1]
    · linarith [(ht k).2]
  · intro k hk; exact (Finset.mem_filter.mp hk).2.1
  · intro l hl
    let Q := S.filter (fun k=>j k=l)
    let e := Q.equivFin.symm
    let k := fun p : Fin Q.card=>(e p).val
    have hk (p : Fin Q.card) : k p∈Q := (e p).property
    have hj (p : Fin Q.card) : j (k p)=l := (Finset.mem_filter.mp (hk p)).2
    have hkinj : Function.Injective k := fun p q hp=>e.injective (Subtype.ext hp)
    have hinj' : Function.Injective (fun p=>i (k p)) := by
      intro p q hpq
      apply hkinj
      apply hinj
      exact Prod.ext ((hj p).trans (hj q).symm) hpq
    have hslow' (p : Fin Q.card) : i (k p)∉Del l ∧ ‖(Zs l (i (k p))).2‖≤logScale N^2 := by
      have hp := hslow (k p)
      rwa [hj p] at hp
    have hLocal := contact_tubes_from_free (Zs l) (Del l) h H r r a M V₀ V₁ hh.le hh1 ha hr le_rfl hM hV (hbox l) hbox'
      hlen (hTube l) (fun p=>τ (k p)) (fun p=>i (k p)) hinj' (fun p=>ht (k p)) hslow'
    have hSub : ∀ p : Fin Q.card,τ (k p)∈Icc (u-(l:ℝ)*h) (u-(l:ℝ)*h+a) ∧
        ‖x+(τ (k p)-(u-(l:ℝ)*h))•v-((Zs l (i (k p))).1+τ (k p)•(Zs l (i (k p))).2)‖≤20*r := by
      intro p
      obtain ⟨ht',hd⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp (hk p)).1).2
      dsimp only [t] at ht'
      rw [hj p] at ht'
      refine ⟨⟨by linarith [ht'.1],by linarith [ht'.2]⟩,?_⟩
      have he : τ (k p)-(u-(l:ℝ)*h)=t (k p)-u := by unfold t; rw [hj p]; ring
      rw [he]
      simpa only [y,hj p] using hd
    have hcount := hLocal (u-(l:ℝ)*h) x v hv₀ hv₁
    have he : (Finset.univ.filter fun p : Fin Q.card=>τ (k p)∈Icc (u-(l:ℝ)*h) (u-(l:ℝ)*h+a) ∧
        ‖x+(τ (k p)-(u-(l:ℝ)*h))•v-((Zs l (i (k p))).1+τ (k p)•(Zs l (i (k p))).2)‖≤20*r)=Finset.univ :=
      Finset.filter_true_of_mem (fun p _=>hSub p)
    rw [he,Finset.card_univ,Fintype.card_fin] at hcount
    exact hcount

end ChaosF.Proofs
