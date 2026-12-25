module
public import ChaosF.Section5.Proofs.CentralCubeSum
public import ChaosF.Section5.Proofs.CentralCubeBaseline
public import ChaosF.Section5.Proofs.CentralCubeUnionPrice
public import ChaosF.Section5.Proofs.CentralCubeCounts

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical

theorem central_cube_degree {N : ℕ} (a : Fin N→Fin N→Phase) {ell tc ts : ℝ}
    (hell : 0<ell) (ht : ts≤tc) (i : Fin N) (K : ℝ)
    (hK : ((univ.filter (fun k=>ts<‖a i k‖ ∨ ts<‖a k i‖)).card:ℝ)≤K) :
    (((univ.erase i).filter (fun k=>ts<‖a i k‖)).card:ℝ)≤K ∧
    rowZ a ell tc i≤K := by
  have hsub : (univ.erase i).filter (fun k=>ts<‖a i k‖)⊆univ.filter (fun k=>ts<‖a i k‖ ∨ ts<‖a k i‖) :=
    fun k hk=>mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp hk).2⟩
  have hcd := (by exact_mod_cast card_le_card hsub : (((univ.erase i).filter (fun k=>ts<‖a i k‖)).card:ℝ)≤_).trans hK
  have hsub' : edges a tc i⊆(univ.erase i).filter (fun k=>ts<‖a i k‖) :=
    fun k hk=>mem_filter.mpr ⟨(mem_filter.mp hk).1,ht.trans_lt (mem_filter.mp hk).2⟩
  refine ⟨hcd,?_⟩
  rw [←(central_row_cap_sum a hell i (tc:=tc)).2.1]
  calc _ ≤ ∑ _k∈edges a tc i,(1:ℝ) := sum_le_sum fun k _=>central_cap_le_one _
       _ = ((edges a tc i).card:ℝ) := by simp
       _ ≤ _ := (by exact_mod_cast card_le_card hsub' : ((edges a tc i).card:ℝ)≤_).trans hcd

/-- Row cover after keeping all the original small-impulse source labels. -/
theorem central_cube_row_cover {N : ℕ} {ι : Type}
    (a : Fin N→Fin N→Phase) {ell tc ts κ : ℝ} (hell : 0<ell)
    (ht : ts≤tc) (ht0 : 0≤ts) (hte : tc=κ*ell) (hκ : 0≤κ)
    (J : Finset ι) (v : ι→ℝ) (hv : ∀ l∈J,0≤v l)
    (i : Fin N) (K : ℝ) (hK : 0≤K)
    (hdeg : (((univ.erase i).filter (fun k=>ts<‖a i k‖)).card:ℝ)≤K)
    (hsmall : ‖∑ k∈(univ.erase i).filter (fun k=>‖a i k‖≤ts),a i k‖≤K*(ts+∑ l∈J,v l)) :
    rowU a ell tc i≤2*K*(κ+∑ l∈J,v l/ell) := by
  have htc0 : 0≤tc := ht0.trans ht
  have hθ := central_small_row_threshold a hell ht htc0 hte i K hK hdeg
  have hts : ts/ell≤κ := by rw [div_le_iff₀ hell,←hte]; exact ht
  have hs : 0≤∑ l∈J,v l/ell := sum_nonneg fun l hl=>div_nonneg (hv l hl) hell.le
  calc
    _ ≤ K*κ+(K*(ts+∑ l∈J,v l))/ell := hθ.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hsmall hell.le))
    _ = K*κ+K*(ts/ell+∑ l∈J,v l/ell) := by rw [mul_div_assoc,add_div,sum_div]
    _ ≤ K*κ+K*(κ+∑ l∈J,v l/ell) := add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hts le_rfl) hK)
    _ ≤ _ := by nlinarith only [mul_nonneg hK hs]

theorem central_cube_off_restrict {N : ℕ} (S T : Finset (Fin N)) (hST : S⊆T) (f : Fin N→Fin N→ℝ)
    (hf : ∀ i j,0≤f i j) : centralOffSum S f≤centralOffSum T f := by
  unfold centralOffSum
  exact (sum_le_sum (fun i _=>sum_le_sum_of_subset_of_nonneg (erase_subset_erase i hST)
    (fun j _ _=>hf i j))).trans (sum_le_sum_of_subset_of_nonneg hST (fun i _ _=>sum_nonneg fun j _=>hf i j))

end ChaosF.Proofs
