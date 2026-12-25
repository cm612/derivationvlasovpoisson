module
public import ChaosF.Section4.StepDefs
public import ChaosF.Section4.Proofs.RatioGeometry
public import ChaosF.Section6.Proofs.CoarseScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
/-- A test of a narrow tube along an arbitrary affine segment. Rebase
at a hit when the segment's initial point is outside the phase box. -/
theorem out_contact_segment {N : ℕ} (h d : ℝ) (hN16 : 16≤N) (hh : 0<h) (hh1 : h≤1) (hd : 0<d) (hd1 : d≤1)
    (Z : Config N) (D : Finset (Fin N)) (C : ℝ) (m : ℕ) (hC : 1≤C)
    (hbox : ∀ i,‖Z i‖≤(N:ℝ)^3)
    (hTube : ∀ x v : Pos, ‖x‖ ≤ 2 * N ^ 3 → ‖v‖ ≤ 2 * N ^ 3 → ∀ u₀ ∈ Set.Icc (-1 : ℝ) 1, ∀ l ∈ Set.Icc (0:ℝ) (10 * h * logScale N ^ 2 / (logScale N ^ 2 + ‖v‖)),
      ((Dᶜ.filter fun j => ‖(Z j).2‖ ≤ logScale N ^ 2 ∧ ∃ u ∈ Set.Icc u₀ (u₀ + l), ‖(x + (u - u₀) • v) - ((Z j).1 + u • (Z j).2)‖ ≤ 20 * d).card : ℝ) ≤ C * logScale N ^ m * (1 + N * h * d ^ 2))
    (x v : Pos) :
    (((Dᶜ.filter fun j=>‖(Z j).2‖≤logScale N^2 ∧ ∃ u∈Set.Icc 0 h,
      ‖(x+u • v)-((Z j).1+u • (Z j).2)‖≤3*d).card):ℝ)≤
        2*(1+‖v‖)*C*logScale N^m*(1+(N:ℝ)*h*d^2) := by
  classical
  have hN : 2 ≤ N := by omega
  let L := logScale N
  have hL : 1≤L := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hh,_⟩ := coarse_scale_bounds N hN; exact hh
  have hL2 : 1≤L^2 := by nlinarith
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN16
  have hC0 := zero_le_one.trans hC
  by_cases hv : ‖v‖ ≤ N
  swap
  · refine le_trans (Nat.cast_le.mpr (Finset.card_le_univ _)) ?_
    rw [Fintype.card_fin]
    have hV : (N:ℝ) ≤ 2*(1+‖v‖) := by linarith [not_le.mp hv, norm_nonneg v]
    exact ((hV.trans (le_mul_of_one_le_right (by positivity) hC)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  let ℓ := h*L^2/(L^2+‖v‖)
  have hℓ : 0<ℓ := by unfold ℓ; positivity
  have hℓh : ℓ≤h := by
    unfold ℓ
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg hh.le (norm_nonneg v)]
  let n := ⌈h/ℓ⌉₊
  let J := Finset.range (n+1)
  let Tube := fun k : ℕ => Dᶜ.filter fun j=>‖(Z j).2‖≤L^2 ∧ ∃ u∈Set.Icc ((k:ℝ)*ℓ) ((k:ℝ)*ℓ+ℓ),
    ‖(x+u • v)-((Z j).1+u • (Z j).2)‖≤3*d
  let J' := J.filter fun (k : ℕ)=>(k:ℝ)*ℓ≤h
  have hcover : (Dᶜ.filter fun j=>‖(Z j).2‖≤L^2 ∧ ∃ u∈Set.Icc 0 h,‖(x+u • v)-((Z j).1+u • (Z j).2)‖≤3*d)⊆J'.biUnion Tube := by
    intro j hj
    obtain ⟨hjD,hslow,u,hu,henc⟩ := mem_filter.mp hj
    let k := ⌊u/ℓ⌋₊
    have hk : (k:ℝ)≤u/ℓ := Nat.floor_le (div_nonneg hu.1 hℓ.le)
    have hk' : u/ℓ<(k:ℝ)+1 := Nat.lt_floor_add_one _
    have hku : (k:ℝ)*ℓ≤u := (le_div_iff₀ hℓ).mp hk
    have huk : u≤(k:ℝ)*ℓ+ℓ := by have hv := (div_lt_iff₀ hℓ).mp hk'; linarith
    have hkn : (k:ℝ)≤(n:ℝ) := hk.trans ((div_le_div_of_nonneg_right hu.2 hℓ.le).trans (Nat.le_ceil _))
    have hkN : k≤n := by exact_mod_cast hkn
    refine mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),hku.trans hu.2⟩,?_⟩
    exact mem_filter.mpr ⟨hjD,hslow,⟨u,⟨hku,huk⟩,henc⟩⟩
  have hTube' (k : ℕ) (hk : k∈J') : ((Tube k).card:ℝ)≤C*L^m*(1+(N:ℝ)*h*d^2) := by
    let u₀ := (k:ℝ)*ℓ
    let x₀ := x+u₀ • v
    have hu₀ : u₀≤h := (mem_filter.mp hk).2
    have hu0 : 0≤u₀ := by unfold u₀; positivity
    by_cases hne : (Tube k).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    obtain ⟨i,hi⟩ := hne
    obtain ⟨_,hslow,u,hu,henc⟩ := mem_filter.mp hi
    have hu' : 0 ≤ u := hu0.trans hu.1
    have hu2 : u ≤ 2 := by linarith only [hu.2, hu₀, hℓh, hh1]
    have hnum : L ≤ 2*(N:ℝ) := by
      unfold L logScale RepulsiveChaos.logScale
      linarith [Real.log_le_sub_one_of_pos (show 0<2*(N:ℝ) by positivity)]
    have hslow' : ‖(Z i).2‖ ≤ (2*(N:ℝ))^2 := hslow.trans (pow_le_pow_left₀ (zero_le_one.trans hL) hnum _)
    have h₁ := norm_add_le (Z i).1 (u • (Z i).2)
    rw [norm_smul,Real.norm_of_nonneg hu'] at h₁
    have hx₀ : ‖x₀‖ ≤ 2*(N:ℝ)^3 := by
      have h₂ := norm_sub_le (x+u • v) ((u-u₀) • v)
      rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hu.1)] at h₂
      rw [show x+u • v-(u-u₀) • v=x₀ by unfold x₀; module] at h₂
      have h₃ := norm_sub_le_norm_sub_add_norm_sub (x+u • v) ((Z i).1+u • (Z i).2) 0
      simp only [sub_zero] at h₃
      have h₄ := mul_le_mul hu2 hslow' (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      have h₅ := mul_le_mul (show u-u₀ ≤ 1 by linarith only [hu.2,hℓh,hh1]) hv (norm_nonneg _) zero_le_one
      nlinarith only [h₁,h₂,h₃,h₄,h₅,henc,hd1,(norm_fst_le _).trans (hbox i),hn,
        mul_le_mul_of_nonneg_right hn (sq_nonneg (N:ℝ))]
    have hv' : ‖v‖ ≤ 2*(N:ℝ)^3 :=
      hv.trans (by nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg (N:ℝ))])
    have htime : u₀∈Icc (-1:ℝ) 1 := ⟨by linarith,hu₀.trans hh1⟩
    have hlen : ℓ∈Set.Icc 0 (10*h*L^2/(L^2+‖v‖)) := ⟨hℓ.le,by unfold ℓ; exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hh.le (sq_nonneg L)]) (by positivity)⟩
    have htest := hTube x₀ v (by exact hx₀) hv' u₀ htime ℓ hlen
    have hsub : Tube k⊆Dᶜ.filter (fun j=>‖(Z j).2‖≤L^2 ∧ ∃ u∈Set.Icc u₀ (u₀+ℓ),
      ‖(x₀+(u-u₀) • v)-((Z j).1+u • (Z j).2)‖≤20*d) := by
      intro j hj
      obtain ⟨hjD,hslow,u,hu,he⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨hjD,hslow,⟨u,hu,?_⟩⟩
      have heq : x₀+(u-u₀) • v=x+u • v := by unfold x₀; module
      rw [heq]
      exact he.trans (by linarith)
    exact (by exact_mod_cast Finset.card_le_card hsub : ((Tube k).card:ℝ)≤_).trans htest
  have hn : ((J'.card:ℝ))≤2*(1+‖v‖) := by
    -- Count just the chunks whose starting point is in the step.
    have hratio : h/ℓ=1+‖v‖/L^2 := by unfold ℓ; field_simp [hh.ne']
    have hratio' : h/ℓ≤1+‖v‖ := by
      rw [hratio]
      linarith [div_le_self (norm_nonneg v) hL2]
    -- n+1 can be 3+|v|, so count floor(h/ell)+1 instead.
    have hsub : J'⊆Finset.range (⌊h/ℓ⌋₊+1) := by
      intro k hk
      have hk' := (le_div_iff₀ hℓ).mpr (mem_filter.mp hk).2
      have hkf : k≤⌊h/ℓ⌋₊ := Nat.le_floor hk'
      exact mem_range.mpr (by omega)
    have hf : (J'.card:ℝ)≤(⌊h/ℓ⌋₊:ℝ)+1 := by exact_mod_cast (Finset.card_le_card hsub).trans_eq (card_range _)
    linarith [Nat.floor_le (div_nonneg hh.le hℓ.le),norm_nonneg v]
  change _≤2*(1+‖v‖)*C*L^m*(1+(N:ℝ)*h*d^2)
  have hcard : (((Dᶜ.filter fun j=>‖(Z j).2‖≤L^2 ∧ ∃ u∈Set.Icc 0 h,‖(x+u • v)-((Z j).1+u • (Z j).2)‖≤3*d).card):ℝ)≤
      ∑ k∈J',((Tube k).card:ℝ) := by exact_mod_cast (Finset.card_le_card hcover).trans card_biUnion_le
  refine hcard.trans ?_
  calc
    _ ≤ ∑ _k∈J',C*L^m*(1+(N:ℝ)*h*d^2) := sum_le_sum hTube'
    _ = (J'.card:ℝ)*(C*L^m*(1+(N:ℝ)*h*d^2)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by ring)
end ChaosF.Proofs
