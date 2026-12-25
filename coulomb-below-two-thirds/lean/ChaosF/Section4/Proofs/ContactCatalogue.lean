module
public import ChaosF.Section4.Proofs.ContactSpeedEnvelope
public import ChaosF.Section5.Proofs.MidDyadicCount

@[expose] public section
namespace ChaosF.Proofs
open Set Classical S4
set_option backward.isDefEq.respectTransparency false

noncomputable def contactClassB (k : ℕ) : ℝ := (2:ℝ)^k
noncomputable def contactClassLo (N k : ℕ) : ℝ :=
  if k=0 then 0 else contactClassB k*logScale N^2/2
noncomputable def contactClassHi (N k : ℕ) : ℝ := 4*contactClassB k*logScale N^2

/-- Only logarithmically many speed classes are needed on the polynomial
box. Class 0 is the low class; each remaining class is dyadic. -/
theorem contact_class_catalogue (N : ℕ) (hN : 2≤N) :
    ∃ J : ℕ, (J:ℝ)≤9*logScale N ∧ ∀ v : Pos,‖v‖≤(N:ℝ)^3 →
      ∃ k≤J, SpeedClass N (contactClassB k) (contactClassLo N k) (contactClassHi N k) v ∧
        (k=0 ∨ contactClassB k*logScale N^2≤‖v‖) := by
  obtain ⟨J,hJ,hJcard⟩ := mid_dyadic_count N 3 hN
  have hL := mid_logScale_one_le N hN
  have hL2 : 1≤logScale N^2 := by nlinarith
  refine ⟨J,by norm_num at hJcard ⊢; exact hJcard,fun v hv=>?_⟩
  by_cases hlo : ‖v‖≤2*logScale N^2
  · exact ⟨0,by omega,Or.inl ⟨by simp [contactClassB],by simp [contactClassLo],
      by simp [contactClassHi,contactClassB],hlo⟩,Or.inl rfl⟩
  · have hcover : ‖v‖≤logScale N^2*(2:ℝ)^J :=
      hv.trans (hJ.le.trans (le_mul_of_one_le_left (by positivity) hL2))
    obtain ⟨m,hm,hm' ,hprev⟩ := mid_dyadic_up (logScale N^2) ‖v‖ (by positivity)
      (by linarith [not_le.mp hlo]) J hcover
    have hm2 : 2≤m := by
      by_contra! h
      interval_cases m <;> norm_num at hm' <;> linarith [not_le.mp hlo]
    let k := m-1
    have hk : k+1=m := by omega
    have hk0 : k≠0 := by omega
    have hklt : k<m := by omega
    have hlow : contactClassB k*logScale N^2≤‖v‖ := by
      unfold contactClassB
      linarith [hprev k hklt]
    have hhigh : ‖v‖≤2*(contactClassB k*logScale N^2) := by
      rw [←hk,show (2:ℝ)^(k+1)=2^k*2 by rw [pow_succ]] at hm'
      exact hm'.trans_eq (by unfold contactClassB; ring)
    refine ⟨k,by omega,Or.inr ⟨contactClassB k*logScale N^2,?_,?_,?_,by unfold contactClassHi; ring,hlow,hhigh⟩,Or.inr hlow⟩
    · exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
    · field_simp
    · simp [contactClassLo,hk0]

/-- Use the preceding deterministic grid point for every contact. -/
noncomputable def contactWindowStart (a u : ℝ) : ℝ := (⌊u/a⌋₊:ℝ)*a

theorem contact_window_start (a u : ℝ) (ha : 0<a) (hu : 0≤u) :
    0≤contactWindowStart a u ∧ contactWindowStart a u≤u ∧ u-contactWindowStart a u≤a := by
  unfold contactWindowStart
  have h1 := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hu ha.le))
  have h2 := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (u/a))
  refine ⟨by positivity,h1,by linarith⟩

theorem contact_window_card {ι : Type*} [Fintype ι] (a tf : ℝ) (ha : 0<a) (htf : 0≤tf)
    (t : ι→ℝ) (ht : ∀ j,t j∈Icc 0 tf) :
    ((Finset.univ.image (fun j=>contactWindowStart a (t j))).card:ℝ)≤1+tf/a := by
  classical
  let K := ⌊tf/a⌋₊
  have hsub : Finset.univ.image (fun j=>contactWindowStart a (t j)) ⊆
      (Finset.range (K+1)).image (fun k : ℕ=>(k:ℝ)*a) := by
    intro s hs
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_image.mpr ⟨⌊t j/a⌋₊,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (ht j).2 ha.le))),rfl⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
  have hfloor : (K:ℝ)≤tf/a := Nat.floor_le (div_nonneg htf ha.le)
  have hc : ((Finset.univ.image (fun j=>contactWindowStart a (t j))).card:ℝ)≤(K:ℝ)+1 := by exact_mod_cast hcard
  linarith

end ChaosF.Proofs
