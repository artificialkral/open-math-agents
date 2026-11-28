import HaslerLayerSupport
import HaslerFermatNine
import HaslerFermatTen

set_option exponentiation.threshold 4096

namespace HaslerLayerCheck

open private subproducts mem_subproducts from HaslerSixCofactor
open private order_test from HaslerOrderInterface
open Mathlib.Tactic.Primality (powMod powMod_def)

private def low : List ℕ := [257,65537,641,6700417,274177,67280421310721,59649589127497217,
  5704689200685129054721,1238926361552897,93461639715357977769163558199606896584051237541638188580280321]
private def nine : List ℕ := [2424833,7455602825647884208337395736200454918783366342657,
  741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737]
private def ten : List ℕ := [45592577,6487031809,4659775785220018543264560743076778192897,
  130439874405488189727484768796509903946608530841611892186895295776832416251471863574140227977573104895898783928842923844831149032913798729088601617946094119449010595906710130531906171018354491609619193912488538116080712299672322806217820753127014424577]

private theorem small_primes : ∀ q∈low, Nat.Prime q := by
  intro q hq
  simp only [low,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
    | exact HaslerPartial.prime_6700417
    | exact HaslerPartial.prime_67280421310721
    | exact HaslerPartial.prime_59649589127497217
    | exact HaslerPartial.prime_5704689200685129054721
    | exact HaslerPartial.prime_1238926361552897
    | exact HaslerPartial.prime_93461639715357977769163558199606896584051237541638188580280321
    | norm_num

private theorem nine_primes : ∀ q∈nine, Nat.Prime q := by
  intro q hq
  simp only [nine,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact HaslerFermatNine.prime_2424833
  · exact HaslerFermatNine.prime_7455602825647884208337395736200454918783366342657
  · exact HaslerFermatNine.prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737

private theorem ten_primes : ∀ q∈ten, Nat.Prime q := by
  intro q hq
  simp only [ten,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact HaslerFermatTen.prime_45592577
  · exact HaslerFermatTen.prime_6487031809
  · exact HaslerFermatTen.prime_4659775785220018543264560743076778192897
  · exact HaslerFermatTen.prime_130439874405488189727484768796509903946608530841611892186895295776832416251471863574140227977573104895898783928842923844831149032913798729088601617946094119449010595906710130531906171018354491609619193912488538116080712299672322806217820753127014424577

/-- An admissible integer must pass every auxiliary Mersenne gcd test. -/
theorem gcd_filter {k : ℕ} (h : k^4-1 ∣ 2^k-1) (L : ℕ) :
    (k^4-1).gcd (2^L-1) ∣ 2^(k.gcd L)-1 := by
  let g := (k^4-1).gcd (2^L-1)
  have h1 := (order_test g k).mpr ((Nat.gcd_dvd_left ..).trans h)
  have h2 := (order_test g L).mpr (Nat.gcd_dvd_right ..)
  exact (order_test g (k.gcd L)).mp (Nat.dvd_gcd h1 h2)

private def screen (k : ℕ) : Bool :=
  [5040,1716,1632,1380].any fun L =>
    !decide ((k^4-1).gcd (2^L-1) ∣ 2^(k.gcd L)-1)

private theorem screen_false {k : ℕ} (h : k^4-1 ∣ 2^k-1) : screen k=false := by
  simp [screen,gcd_filter h]

private def rejected (k : ℕ) : Bool :=
  screen k || powMod 2 k (k+1) != 1 || powMod 2 k (k^2+1) != 1

private theorem rejected_false {k : ℕ} (hk : 1<k) (he : 2∣k)
    (h : k^4-1 ∣ 2^k-1) : rejected k=false := by
  have ho := (HaslerOrderInterface.admissible_iff_three_orders hk he).mp h
  have powcheck (m : ℕ) (hm : 1<m) (hd : orderOf (2:ZMod m)∣k) : powMod 2 k m=1 := by
    rw [powMod_def]
    have hx : (1:ℕ) ≡ 2^k [MOD m] := (Nat.modEq_iff_dvd' (Nat.one_le_pow k 2 (by decide))).mpr ((order_test m k).mp hd)
    change 1%m = 2^k%m at hx
    exact hx.symm.trans (Nat.mod_eq_of_lt hm)
  have h1 := powcheck _ (by omega) ho.2.1
  have h2 := powcheck _ (by nlinarith) ho.2.2
  simp [rejected,screen_false h,h1,h2]

private def children (D : ℕ) (lo hi : List ℕ) : List ℕ :=
  (((subproducts lo).map (255*·)).filter (fun A => (A+1)%D==0)).flatMap fun A =>
    (((subproducts hi).filter (1<·)).map fun B => A*B+1)

private theorem occurs {t k : ℕ} (ht : 5≤t+1) (hk : 1<k)
    (hd : orderOf (2:ZMod (k-1))=2^(t+1)) (hdk : 2^(t+1)∣k)
    (lo hi : List ℕ) (hlo : ∀q∈lo,Nat.Prime q) (hhi : ∀q∈hi,Nat.Prime q)
    (hl : 2^(2^t)-1=255*lo.prod) (hh : 2^(2^t)+1=hi.prod) :
    k ∈ children (2^(t+1)) lo hi := by
  obtain ⟨B,hab,hB,hf,hx,_,_,_,_⟩ := HaslerLayerDescent.remove_highest_layer hk hd hdk
  let A := (k-1).gcd (2^(2^t)-1)
  have ha : A∣2^(2^t)-1 := Nat.gcd_dvd_right ..
  have h255 : 255∣A := Nat.dvd_gcd (HaslerPartial.h2_predecessor_dvd_255 hk ht hd hdk)
    ((Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1<(2:ℕ))).mpr
      (pow_dvd_pow 2 (by omega : 3≤t)))
  obtain ⟨r,hr⟩ := h255
  rw [hr,hl,mul_dvd_mul_iff_left (by decide : (255:ℕ)≠0)] at ha
  exact List.mem_flatMap.mpr ⟨A,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r,mem_subproducts lo hlo ha,hr.symm⟩,
      beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hx)⟩,
    List.mem_map.mpr ⟨B,List.mem_filter.mpr ⟨mem_subproducts hi hhi (hh ▸ hf),by simpa using hB⟩,
      by change k-1=A*B at hab; omega⟩⟩

/-- At predecessor order 1024 the unique Hasler solution is 2^1024. -/
theorem at_1024 {k : ℕ} (hk : 1<k) (hd : orderOf (2:ZMod (k-1))=1024)
    (hdk : 1024∣k) (h : k^4-1∣2^k-1) : k=2^1024 := by
  have hm := occurs (t:=9) (by decide) hk hd hdk low nine small_primes nine_primes (by decide) (by decide)
  have cert : ∀ k ∈ children 1024 low nine, k=2^1024 ∨ rejected k=true := by decide +kernel
  exact (cert k hm).resolve_right (by rw [rejected_false hk ((by decide : 2∣1024).trans hdk) h]; decide)

end HaslerLayerCheck
#print axioms HaslerLayerCheck.gcd_filter
#print axioms HaslerLayerCheck.at_1024