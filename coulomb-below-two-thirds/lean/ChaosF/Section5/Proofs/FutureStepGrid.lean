module
public import ChaosF.Section4.Proofs.PartitionLengths
public import ChaosF.Section5.Proofs.FutureScaleSetup

@[expose] public section
namespace ChaosF.Proofs
open Set Finset

/-- The observation mesh has a finite explicit presentation,
including the clipped terminal time. -/
theorem future_obs_mesh (T : ℝ) (_hT : 0≤T) (N : ℕ) (hN : 1≤N) :
    ∀ te∈obsMesh T N,∃ l≤⌈T/(N:ℝ)^(-10:ℝ)⌉₊,te=min T ((l:ℝ)*(N:ℝ)^(-10:ℝ)) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  let d := (N:ℝ)^(-10:ℝ)
  have hd : 0<d := Real.rpow_pos_of_pos hn _
  intro te hte
  obtain ⟨l,he⟩ := hte
  by_cases h : l≤⌈T/d⌉₊
  · exact ⟨l,h,he⟩
  · have hceil : T/d≤(⌈T/d⌉₊:ℝ) := Nat.le_ceil _
    have hl : (⌈T/d⌉₊:ℝ)≤l := by exact_mod_cast (le_of_lt (lt_of_not_ge h))
    have hT' : T≤(l:ℝ)*d := (div_le_iff₀ hd).mp (hceil.trans hl)
    have hT'' : T≤(⌈T/d⌉₊:ℝ)*d := (div_le_iff₀ hd).mp hceil
    exact ⟨⌈T/d⌉₊,le_rfl,by simpa only [d,min_eq_left hT',min_eq_left hT''] using he⟩

/-- Every shortened step lies inside [0,te], and its length is at
most the partition length. -/
theorem future_step_grid_bounds (l te : ℝ) (hl : 0<l) (_hte : 0≤te) (j : ℕ) (hj : j<nSteps l te) :
    0≤startOf l j ∧ startOf l j≤endOf l te j ∧ endOf l te j≤te ∧ endOf l te j-startOf l j≤l := by
  have hlt : (j:ℝ)<te/l := by
    by_contra! h
    have hceil := (Nat.ceil_le).2 h
    unfold nSteps at hj
    omega
  have hj' : (j:ℝ)*l<te := (lt_div_iff₀ hl).mp hlt
  unfold startOf endOf
  refine ⟨by positivity,le_min (by nlinarith [show (0:ℝ)≤j by positivity]) hj'.le,min_le_right _ _,?_⟩
  have hmin := min_le_left ((j+1:ℝ)*l) te
  linarith

/-- All possible inner steps at observation times form a deterministic
finite family whose card is polynomial in N. -/
theorem future_inner_step_grid (T : ℝ) (hT : 0<T) :
    ∃ k N₀ : ℕ,∀ N≥N₀,2≤N → ∃ F : Finset (ℝ×ℝ),(F.card:ℝ)≤(N:ℝ)^k ∧
      (∀ p∈F,0≤p.1 ∧ p.1≤p.2 ∧ p.2≤T ∧ p.2-p.1≤scH N) ∧
      ∀ te∈obsMesh T N,∀ j<nSteps (innerLen T N) te,
        (startOf (innerLen T N) j,endOf (innerLen T N) te j)∈F := by
  classical
  obtain ⟨Np,hNp⟩ := partition_lengths_proof T hT
  obtain ⟨Nc,hNc⟩ := sp_absorb (4*(T+1)*(T+1)) 1 one_pos
  refine ⟨14,max Np Nc,?_⟩
  intro N hN h2
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  let l := innerLen T N
  let d := (N:ℝ)^(-10:ℝ)
  have hd : 0<d := Real.rpow_pos_of_pos hn _
  obtain ⟨_,_,_,_,_,hlrange,_,_,_⟩ := hNp N (by omega)
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hl : 0<l := (half_pos hh).trans_le hlrange.1
  have hll : l≤scH N := hlrange.2
  let M := ⌈T/d⌉₊+1
  let K := ⌈T/l⌉₊
  let te := fun n : ℕ=>min T ((n:ℝ)*d)
  let F := ((range M).product (range K)).filter (fun p=>p.2<nSteps l (te p.1))
  let g := fun p : ℕ×ℕ=>(startOf l p.2,endOf l (te p.1) p.2)
  have hM : (M:ℝ)≤(T+2)*(N:ℝ)^10 := by
    have hceil := Nat.ceil_lt_add_one (div_nonneg hT.le hd.le)
    have he : T/d=T*(N:ℝ)^10 := by unfold d; rw [Real.rpow_neg hn.le,div_inv_eq_mul]; norm_num [Real.rpow_natCast]
    have hMc : (M:ℝ)<T*(N:ℝ)^10+2 := by unfold M; push_cast; linarith [he]
    unfold M at hMc; push_cast at hMc
    unfold M; push_cast
    have hpow := one_le_pow₀ hn1 (n:=10)
    nlinarith only [hMc,hpow]
  have hK : (K:ℝ)≤(2*T+1)*(N:ℝ) := by
    have he : (1:ℝ)/(N:ℝ)≤scH N := by
      rw [one_div,← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [scH,powScale,eta])
    have hl' : 1/(2*(N:ℝ))≤l := by
      have hh' : 1/(2*(N:ℝ))=(1/(N:ℝ))/2 := by ring
      rw [hh']; exact (div_le_div_of_nonneg_right he (by norm_num)).trans hlrange.1
    have hbound : T/l≤2*T*N := by
      apply (div_le_iff₀ hl).2
      have hh := (div_le_iff₀ (by positivity : 0<2*(N:ℝ))).mp hl'
      nlinarith only [mul_le_mul_of_nonneg_left hh hT.le]
    have hc := Nat.ceil_lt_add_one (div_nonneg hT.le hl.le)
    unfold K; linarith
  have hFcard : ((F.image g).card:ℝ)≤(N:ℝ)^14 := by
    have hb : ((F.image g).card:ℝ)≤(M:ℝ)*(K:ℝ) := by
      have he := (card_image_le (s:=F) (f:=g)).trans (card_le_card (filter_subset _ _))
      change (F.image g).card≤((range M) ×ˢ (range K)).card at he
      rw [card_product,card_range,card_range] at he
      exact_mod_cast he
    have hc : (T+2)*(2*T+1)≤4*(T+1)*(T+1) := by nlinarith
    have hcoef : (T+2)*(2*T+1)≤(N:ℝ) := hc.trans (by simpa using hNc N (by omega))
    calc
      _ ≤ (M:ℝ)*(K:ℝ) := hb
      _ ≤ ((T+2)*(N:ℝ)^10)*((2*T+1)*(N:ℝ)) := mul_le_mul hM hK (Nat.cast_nonneg _) (by positivity)
      _ = ((T+2)*(2*T+1))*(N:ℝ)^11 := by ring
      _ ≤ (N:ℝ)*(N:ℝ)^11 := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ hn1 (by norm_num : 12≤14)
  refine ⟨F.image g,hFcard,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    have hte : 0≤te x.1 := le_min hT.le (by positivity)
    have h := future_step_grid_bounds l (te x.1) hl hte x.2 (mem_filter.mp hx).2
    exact ⟨h.1,h.2.1,h.2.2.1.trans (min_le_left _ _),h.2.2.2.trans hll⟩
  · intro te' hte' j hj
    obtain ⟨n,hn,he⟩ := future_obs_mesh T hT.le N (by omega) te' hte'
    change n≤⌈T/d⌉₊ at hn
    have het : te'=te n := he
    apply mem_image.mpr
    refine ⟨(n,j),?_,?_⟩
    · apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_range.mpr (by unfold M; omega),mem_range.mpr ?_⟩,?_⟩
      · have ht : te'≤T := het ▸ min_le_left _ _
        have hceil : nSteps l te'≤K := Nat.ceil_mono (div_le_div_of_nonneg_right ht hl.le)
        exact hj.trans_le hceil
      · simpa only [← het] using hj
    · simp only [g,← het,l]
end ChaosF.Proofs
