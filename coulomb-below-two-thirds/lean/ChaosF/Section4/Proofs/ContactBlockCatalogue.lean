module
public import ChaosF.Section4.Proofs.ContactTubeShift
public import ChaosF.Section4.Proofs.ContactCatalogue
public import ChaosF.Section4.Proofs.ContactBlockRates
public import ChaosF.Section4.Proofs.ContactSpeedGrid

@[expose] public section
namespace ChaosF.Proofs
open Set Classical MeasureTheory S4
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 700000 in
/-- Sum the block speed-class count on a set of step/label pairs. -/
theorem contact_block_all_classes (C Cs : ℝ) (m : ℕ) (hC : 0<C) (hCs : 0≤Cs) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N →
      ∀ (γ : ℝ→Config N) (tf t₀ h : ℝ),0≤tf → 0<h → h≤scH N → hc' N≤h →
      (∀ u∈Icc 0 tf,∀ i,‖(γ u i).2‖≤(N:ℝ)^3) →
      (∀ u∈Icc 0 tf,∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(γ u i).2‖),(1+‖(γ u i).2‖)≤Cs*likelihoodScale N) →
      ∀ (Zs : ℕ→Config N) (Del : ℕ→Finset (Fin N)) (M : ℝ),1≤M →
      (∀ j i,‖(Zs j i).1‖≤(N:ℝ)^3) →
      (∀ j,∀ x v : Pos,‖x‖≤2*(N:ℝ)^3 → ‖v‖≤2*(N:ℝ)^3 →
        ∀ u₀∈Icc (-1:ℝ) 1,∀ l∈Icc 0 (10*hc' N*logScale N^2/(logScale N^2+‖v‖)),
        (((Del j)ᶜ.filter fun i=>‖(Zs j i).2‖≤logScale N^2 ∧
          ∃ u∈Icc u₀ (u₀+l),‖x+(u-u₀)•v-((Zs j i).1+u•(Zs j i).2)‖≤20*rc' N).card:ℝ)≤M) →
      ∀ (S : Finset (ℕ×Fin N)) (τ : ℕ×Fin N→ℝ) (partner : ℕ×Fin N→Fin N) (U : Finset (Fin N)),
      ((S.card:ℝ)≤(N:ℝ)^10) →
      (∀ k∈S,k.2∉Del k.1 ∧ ‖(Zs k.1 k.2).2‖≤logScale N^2 ∧ τ k∈Icc 0 h ∧
        ((k.1:ℝ)*h+τ k-t₀)∈Icc 0 tf ∧ partner k∈U ∧
        ‖(γ ((k.1:ℝ)*h+τ k-t₀) (partner k)).1-((Zs k.1 k.2).1+τ k•(Zs k.1 k.2).2)‖≤3*rc' N) →
      (∀ (n : ℕ) (u : Fin n→ℝ) (y : Fin n→Pos) (i : Fin n→Fin N) (B V₀ V₁ M' : ℝ),
        (n:ℝ)≤(N:ℝ)^10 → 1≤M' →
        (∀ j,u j∈Icc 0 tf ∧ i j∈U ∧ ‖(γ (u j) (i j)).1-y j‖≤3*rc' N ∧ SpeedClass N B V₀ V₁ (γ (u j) (i j)).2) →
        ContactTubes u y (hc' N/B) (20*rc' N) M' V₀ V₁ →
        (n:ℝ)≤C*logScale N^m*(M'*(likelihoodScale N*(1+scBigH N/hc' N)))) →
      (S.card:ℝ)≤30*C*M*logScale N^(m+1)*(likelihoodScale N*(1+scBigH N/hc' N)) := by
  obtain ⟨n₁,hn₁⟩ := mk_absorb 4 (260940/1000000:ℝ) (by norm_num)
  obtain ⟨n₂,hn₂⟩ := exists_nat_ge (2*Cs)
  refine ⟨max 20 (max n₁ n₂),?_⟩
  intro N hN hN2 γ tf t₀ h htf hh hth hHC hvel hFast Zs Del M hM hbox hTube S τ partner U hn hContact hClass
  have hn0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn20 : (20:ℝ)≤N := by exact_mod_cast (show 20≤N by omega)
  have hL := mid_logScale_one_le N hN2
  have hL' : logScale N≤2*(N:ℝ) := by
    unfold logScale RepulsiveChaos.logScale
    linarith [Real.log_le_sub_one_of_pos (show 0<2*(N:ℝ) by positivity)]
  have hL2 : logScale N^2≤4*(N:ℝ)^2 := by nlinarith [pow_le_pow_left₀ (by linarith : 0≤logScale N) hL' 2]
  let H := hc' N
  let r := rc' N
  have hHbig : 0<scBigH N := by unfold scBigH powScale; positivity
  have hp : 0≤likelihoodScale N := by unfold likelihoodScale; positivity
  have hLn : 0≤logScale N := by linarith
  obtain ⟨hw,hwW,hW1,hH,hr,hhr⟩ := contact_block_basic_scales N (by omega)
  have hh1 : h≤1 := hth.trans (by unfold scH powScale; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta]))
  have hR1 : r≤1 := by
    unfold r rc'
    apply max_le
    · unfold scd powScale; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
    · exact (mul_le_of_le_one_right hH.le (hwW.trans hW1)).trans (hHC.trans hh1)
  have hhc : hc' N=(N:ℝ)^(-(260940:ℝ)/1000000) := by
    unfold hc' scD powScale eta
    rw [←Real.rpow_mul hn0.le,←Real.rpow_add hn0]
    congr 1; norm_num
  have hHsmall : H≤1/4 := by
    have hh := hn₁ N (by omega)
    have hp : 0<(N:ℝ)^(260940/1000000:ℝ) := Real.rpow_pos_of_pos hn0 _
    unfold H
    rw [hhc,show -(260940:ℝ)/1000000= -(260940/1000000:ℝ) by norm_num,Real.rpow_neg hn0.le]
    rw [inv_eq_one_div,div_le_iff₀ hp]
    linarith
  let t := fun k : ℕ×Fin N=>(k.1:ℝ)*h+τ k-t₀
  obtain ⟨J,hJ,hcat⟩ := contact_class_catalogue N hN2
  let k := fun q : ℕ×Fin N=>if hq : q∈S then Classical.choose (hcat (γ (t q) (partner q)).2 (hvel (t q) (hContact q hq).2.2.2.1 (partner q))) else 0
  have hk (q : ℕ×Fin N) (hq : q∈S) :
    k q≤J ∧ SpeedClass N (contactClassB (k q)) (contactClassLo N (k q)) (contactClassHi N (k q)) (γ (t q) (partner q)).2 ∧
      (k q=0 ∨ contactClassB (k q)*logScale N^2≤‖(γ (t q) (partner q)).2‖) := by
    unfold k; rw [dif_pos hq]
    exact Classical.choose_spec (hcat _ (hvel _ (hContact q hq).2.2.2.1 _))
  have hcount (c : ℕ) (hc : c<J+1) :
      ((S.filter (fun q=>k q=c)).card:ℝ)≤3*C*M*logScale N^m*(likelihoodScale N*(1+scBigH N/hc' N)) := by
    let Q := S.filter (fun q=>k q=c)
    by_cases hQ : Q.Nonempty
    swap
    · change (Q.card:ℝ)≤_
      rw [Finset.not_nonempty_iff_eq_empty.mp hQ]
      simp only [Finset.card_empty,Nat.cast_zero]
      positivity [show 0≤M by linarith,show 0<hc' N from hH]
    obtain ⟨q₀,hq₀⟩ := hQ
    have hqS := (Finset.mem_filter.mp hq₀).1
    have hqClass := (Finset.mem_filter.mp hq₀).2
    let B := contactClassB c
    let V₀ := contactClassLo N c
    let V₁ := contactClassHi N c
    let v₀ := (γ (t q₀) (partner q₀)).2
    have hclass : SpeedClass N B V₀ V₁ v₀ := by
      have h := (hk q₀ hqS).2.1
      rw [hqClass] at h; exact h
    have hB : 1≤B := (contact_speed_parameters N hL B V₀ V₁ v₀ hclass).1
    have hB0 : 0<B := by linarith
    let a := H/B
    have ha : 0<a := div_pos hH hB0
    have haH : a≤H := div_le_self hH.le hB
    have hV₁ : V₁≤2*(N:ℝ)^3 := by
      by_cases hlow : c=0
      · unfold V₁ contactClassHi contactClassB
        rw [hlow,pow_zero]; norm_num
        nlinarith [mul_le_mul_of_nonneg_right hn20 (sq_nonneg (N:ℝ))]
      · have hv : B*logScale N^2≤‖v₀‖ := by
          have he := (hk q₀ hqS).2.2
          rw [hqClass] at he; exact he.resolve_left hlow
        have hv' : logScale N^2/2≤‖v₀‖ := (show logScale N^2/2≤logScale N^2 by nlinarith [sq_nonneg (logScale N)]).trans
          ((le_mul_of_one_le_left (sq_nonneg (logScale N)) hB).trans hv)
        have hmem : partner q₀∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(γ (t q₀) i).2‖) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv'⟩
        have h1 := (Finset.single_le_sum (f:=fun i=>1+‖(γ (t q₀) i).2‖) (fun i _=>by positivity) hmem).trans (hFast (t q₀) (hContact q₀ hqS).2.2.2.1)
        have hp : likelihoodScale N≤(N:ℝ) := by
          unfold likelihoodScale; exact (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta] : 100315*eta≤1)).trans_eq (Real.rpow_one _)
        have hNcs : 2*Cs≤N := hn₂.trans (by exact_mod_cast (show n₂≤N by omega))
        change 4*B*logScale N^2≤_
        nlinarith [mul_le_mul_of_nonneg_left hp hCs,mul_le_mul_of_nonneg_right hNcs hn0.le]
    have hlen (v : Pos) (hlo : V₀≤‖v‖) (hhi : ‖v‖≤V₁) :
        a≤10*H*logScale N^2/(logScale N^2+‖v‖) := by
      have hL0 : 0<logScale N^2 := by positivity
      have he : logScale N^2+‖v‖≤5*B*logScale N^2 := by
        change ‖v‖≤4*B*logScale N^2 at hhi
        nlinarith [mul_le_mul_of_nonneg_right hB (sq_nonneg (logScale N))]
      apply (le_div_iff₀ (by positivity : 0<logScale N^2+‖v‖)).mpr
      calc
        _ ≤ a*(5*B*logScale N^2) := mul_le_mul_of_nonneg_left he ha.le
        _ = 5*H*logScale N^2 := by unfold a; field_simp
        _ ≤ _ := by linarith [mul_nonneg hH.le (sq_nonneg (logScale N))]
    have hboxnum : h*logScale N^2+20*r+a*(2*(N:ℝ)^3)≤(N:ℝ)^3 := by
      have h1 := mul_le_mul hh1 hL2 (sq_nonneg _) (by norm_num : (0:ℝ)≤1)
      have h2 := mul_le_mul_of_nonneg_left hR1 (by norm_num : (0:ℝ)≤20)
      have h3 := mul_le_mul_of_nonneg_right (haH.trans hHsmall) (by positivity : 0≤2*(N:ℝ)^3)
      nlinarith [mul_le_mul_of_nonneg_right hn20 (sq_nonneg (N:ℝ))]
    let e := Q.equivFin.symm
    let q := fun j : Fin Q.card=>(e j).val
    have hq (j : Fin Q.card) : q j∈Q := (e j).property
    have hinj : Function.Injective q := fun j j' h=>e.injective (Subtype.ext h)
    let jj := fun j=>(q j).1
    let ii := fun j=>(q j).2
    let tt := fun j=>τ (q j)
    let yy := fun j=>(Zs (jj j) (ii j)).1+tt j•(Zs (jj j) (ii j)).2
    let pp := fun j=>partner (q j)
    have hQ' (j : Fin Q.card) := hContact (q j) (Finset.mem_filter.mp (hq j)).1
    have hTube' : ContactTubes (fun j=>(jj j:ℝ)*h+tt j) yy a (20*r) (3*M) V₀ V₁ :=
      contact_block_tubes_from_steps Zs Del h H r a M V₀ V₁ hh hh1 ha.le (haH.trans hHC) hr.le (by linarith) hV₁ hbox hboxnum hlen hTube
        jj ii (fun x y h=>hinj (by exact h)) tt (fun j=>(hQ' j).2.2.1) (fun j=>⟨(hQ' j).1,(hQ' j).2.1⟩)
    have hTube'' := contact_tubes_shift (fun j=>(jj j:ℝ)*h+tt j) yy a (20*r) (3*M) V₀ V₁ t₀ hTube'
    have hsize : (Q.card:ℝ)≤(N:ℝ)^10 := (by exact_mod_cast Finset.card_filter_le S _ : (_:ℝ)≤S.card).trans hn
    have hcontact' (j : Fin Q.card) :
      t (q j)∈Icc 0 tf ∧ pp j∈U ∧ ‖(γ (t (q j)) (pp j)).1-yy j‖≤3*r ∧ SpeedClass N B V₀ V₁ (γ (t (q j)) (pp j)).2 := by
      have he := hQ' j
      refine ⟨he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2,?_⟩
      have hcl := (hk (q j) (Finset.mem_filter.mp (hq j)).1).2.1
      rw [(Finset.mem_filter.mp (hq j)).2] at hcl; exact hcl
    have hres := hClass Q.card (fun j=>t (q j)) yy pp B V₀ V₁ (3*M) hsize (by linarith) hcontact' hTube''
    exact hres.trans_eq (by ring)
  have hsum : (S.card:ℝ)=∑ c∈Finset.range (J+1),((S.filter (fun q=>k q=c)).card:ℝ) := by
    simp_rw [Finset.card_eq_sum_ones,Nat.cast_sum,Nat.cast_one]
    rw [←Finset.sum_fiberwise_of_maps_to (s:=S) (t:=Finset.range (J+1)) (g:=k) (fun q hq=>Finset.mem_range.mpr (by have he := (hk q hq).1; omega)) (fun _=>(1:ℝ))]
  calc
    _ = _ := hsum
    _ ≤ ∑ _c∈Finset.range (J+1),3*C*M*logScale N^m*(likelihoodScale N*(1+scBigH N/hc' N)) :=
      Finset.sum_le_sum fun c hc=>hcount c (Finset.mem_range.mp hc)
    _ = ((J+1:ℕ):ℝ)*(3*C*M*logScale N^m*(likelihoodScale N*(1+scBigH N/hc' N))) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      have hJ' : ((J+1:ℕ):ℝ)≤10*logScale N := by push_cast; linarith
      have h := mul_le_mul_of_nonneg_right hJ' (show 0≤3*C*M*logScale N^m*(likelihoodScale N*(1+scBigH N/hc' N)) by positivity [show 0≤M by linarith,show 0<hc' N from hH])
      simpa only [pow_succ] using h.trans_eq (by ring)
end ChaosF.Proofs
