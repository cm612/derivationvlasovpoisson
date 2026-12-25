module
public import ChaosF.Section4.Proofs.RegularFastTube

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

noncomputable def contactReverse {N : ℕ} (Z : Config N) : Config N := fun i=>((Z i).1,-(Z i).2)

theorem contact_reverse_norm {N : ℕ} (Z : Config N) (i : Fin N) : ‖contactReverse Z i‖=‖Z i‖ := by
  simp [contactReverse,Prod.norm_def]

/-- A negative-time free-flight visitor can be covered in increasing time
after reversing all velocities. The original tube test permits starting
times in [-1,1]. We only use windows contained in [0,h] after reversal. -/
theorem regular_backward_tube {N : ℕ} (h d : ℝ) (hN : 2≤N) (hh : 0<h) (hh1 : h≤1) (hd : 0<d)
    (Z : Config N) (D : Finset (Fin N)) (C : ℝ) (m : ℕ) (hC : 0≤C)
    (hbox : ∀ i,‖Z i‖≤(N:ℝ)^3)
    (hTube : ∀ x v : Pos, ‖x‖≤2*(N:ℝ)^3 → ‖v‖≤2*(N:ℝ)^3 → ∀ u₀∈Set.Icc (-1:ℝ) 1,
      ∀ l∈Set.Icc 0 (10*h*logScale N^2/(logScale N^2+‖v‖)),
      ((Dᶜ.filter fun j=>‖(Z j).2‖≤logScale N^2 ∧ ∃ u∈Set.Icc u₀ (u₀+l),
        ‖x+(u-u₀)•v-((Z j).1+u•(Z j).2)‖≤20*d).card:ℝ)≤C*logScale N^m*(1+N*h*d^2))
    (i : Fin N) :
    ((Dᶜ.filter fun j=>‖(Z j).2‖≤logScale N^2 ∧ ∃ u∈Set.Icc (-h) 0,
      ‖((Z i).1+u•(Z i).2)-((Z j).1+u•(Z j).2)‖≤3*d).card:ℝ)≤
        2*(1+‖(Z i).2‖)*C*logScale N^m*(1+(N:ℝ)*h*d^2) := by
  -- Use the same short windows as regular_fast_tube, but reversed in time.
  let x := (Z i).1
  let v := (Z i).2
  let L := logScale N
  have hL : 1≤L := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hh,_⟩ := coarse_scale_bounds N hN; exact hh
  have hL2 : 1≤L^2 := by nlinarith
  let ℓ := h*L^2/(L^2+‖v‖)
  have hℓ : 0<ℓ := by unfold ℓ; positivity
  have hℓh : ℓ≤h := by
    unfold ℓ
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg hh.le (norm_nonneg v)]
  let J := (Finset.range (⌊h/ℓ⌋₊+1))
  let Tube := fun k : ℕ => Dᶜ.filter fun j=>‖(Z j).2‖≤L^2 ∧ ∃ u∈Set.Icc (-(min h (((k:ℝ)+1)*ℓ))) (-((k:ℝ)*ℓ)),
    ‖(x+u•v)-((Z j).1+u•(Z j).2)‖≤3*d
  have hcover : (Dᶜ.filter fun j=>‖(Z j).2‖≤L^2 ∧ ∃ u∈Set.Icc (-h) 0,‖(x+u•v)-((Z j).1+u•(Z j).2)‖≤3*d)⊆J.biUnion Tube := by
    intro j hj
    obtain ⟨hjD,hslow,u,hu,henc⟩ := mem_filter.mp hj
    let k := ⌊(-u)/ℓ⌋₊
    have hu0 : 0≤-u := by linarith [hu.2]
    have hk : (k:ℝ)≤(-u)/ℓ := Nat.floor_le (div_nonneg hu0 hℓ.le)
    have hk' : (-u)/ℓ<(k:ℝ)+1 := Nat.lt_floor_add_one _
    have hku : (k:ℝ)*ℓ≤-u := (le_div_iff₀ hℓ).mp hk
    have huk : -u≤((k:ℝ)+1)*ℓ := ((div_lt_iff₀ hℓ).mp hk').le
    have hkN : k≤⌊h/ℓ⌋₊ := Nat.le_floor (hk.trans (div_le_div_of_nonneg_right (by linarith [hu.1]) hℓ.le))
    refine mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),mem_filter.mpr ⟨hjD,hslow,u,?_ ,henc⟩⟩
    exact ⟨by linarith [le_min (show -u≤h by linarith [hu.1]) huk],by linarith⟩
  have hTube' (k : ℕ) (hk : k∈J) : ((Tube k).card:ℝ)≤C*L^m*(1+(N:ℝ)*h*d^2) := by
    let u₀ := -(min h (((k:ℝ)+1)*ℓ))
    let x₀ := x+u₀•v
    let len := -((k:ℝ)*ℓ)-u₀
    have hkf : k≤⌊h/ℓ⌋₊ := by have he := mem_range.mp hk; omega
    have hkh : (k:ℝ)*ℓ≤h := (le_div_iff₀ hℓ).mp ((by exact_mod_cast hkf : (k:ℝ)≤⌊h/ℓ⌋₊).trans (Nat.floor_le (div_nonneg hh.le hℓ.le)))
    have hu₀ : u₀∈Set.Icc (-h) 0 := by unfold u₀; exact ⟨neg_le_neg (min_le_left _ _),neg_nonpos.mpr (le_min hh.le (by positivity))⟩
    have hu₀' : u₀∈Set.Icc (-1:ℝ) 1 := ⟨by linarith [hu₀.1],by linarith [hu₀.2]⟩
    have hlen : len∈Set.Icc 0 (10*h*L^2/(L^2+‖v‖)) := by
      have hl0 : 0≤len := by unfold len u₀; have hp := le_min hkh (show (k:ℝ)*ℓ≤((k:ℝ)+1)*ℓ by linarith); linarith
      have hl1 : len≤ℓ := by unfold len u₀; linarith [min_le_right h (((k:ℝ)+1)*ℓ)]
      exact ⟨hl0,hl1.trans (by unfold ℓ; exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hh.le (sq_nonneg L)]) (by positivity))⟩
    have hv : ‖v‖≤(N:ℝ)^3 := (norm_snd_le _).trans (hbox i)
    have hx : ‖x‖≤(N:ℝ)^3 := (norm_fst_le _).trans (hbox i)
    have hx₀ : ‖x₀‖≤2*(N:ℝ)^3 := by
      unfold x₀
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs]
      have hU : |u₀|≤1 := abs_le.mpr hu₀'
      nlinarith [mul_le_mul hU hv (norm_nonneg _) (by norm_num)]
    have htest := hTube x₀ v hx₀ (hv.trans (by nlinarith [show 0≤(N:ℝ)^3 by positivity])) u₀ hu₀' len hlen
    have hsub : Tube k⊆Dᶜ.filter (fun j=>‖(Z j).2‖≤L^2 ∧ ∃ u∈Set.Icc u₀ (u₀+len),
      ‖(x₀+(u-u₀)•v)-((Z j).1+u•(Z j).2)‖≤20*d) := by
      intro j hj
      obtain ⟨hjD,hslow,u,hu,he⟩ := mem_filter.mp hj
      have hel : u₀+len=-((k:ℝ)*ℓ) := by unfold len; ring
      refine mem_filter.mpr ⟨hjD,hslow,u,⟨hu.1,by rw [hel]; exact hu.2⟩,?_⟩
      have heq : x₀+(u-u₀)•v=x+u•v := by unfold x₀; module
      rw [heq]; exact he.trans (by linarith)
    exact (by exact_mod_cast Finset.card_le_card hsub : ((Tube k).card:ℝ)≤_).trans htest
  have hn : (J.card:ℝ)≤2*(1+‖v‖) := by
    have hratio : h/ℓ=1+‖v‖/L^2 := by unfold ℓ; field_simp [hh.ne']
    have hratio' : h/ℓ≤1+‖v‖ := by rw [hratio]; linarith [div_le_self (norm_nonneg v) hL2]
    unfold J; rw [card_range]; push_cast
    linarith [(Nat.floor_le (div_nonneg hh.le hℓ.le) : (⌊h/ℓ⌋₊:ℝ)≤h/ℓ),norm_nonneg v]
  change _≤2*(1+‖v‖)*C*L^m*(1+(N:ℝ)*h*d^2)
  have hcard : (((Dᶜ.filter fun j=>‖(Z j).2‖≤L^2 ∧ ∃ u∈Set.Icc (-h) 0,‖(x+u•v)-((Z j).1+u•(Z j).2)‖≤3*d).card):ℝ)≤
      ∑ k∈J,((Tube k).card:ℝ) := by exact_mod_cast (Finset.card_le_card hcover).trans card_biUnion_le
  refine hcard.trans ?_
  calc
    _ ≤ ∑ _k∈J,C*L^m*(1+(N:ℝ)*h*d^2) := sum_le_sum hTube'
    _ = (J.card:ℝ)*(C*L^m*(1+(N:ℝ)*h*d^2)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by ring)
end ChaosF.Proofs
