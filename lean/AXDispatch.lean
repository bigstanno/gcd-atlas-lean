import AXKnot
import AXInteger
namespace Pairing.Work.Growth.AX
open Finset Board
set_option maxHeartbeats 8000000
set_option maxRecDepth 36000
attribute [local irreducible] nScore acHigh acLow

def support21 : List ℕ := [36,196,441,784,1225,1764,3969,4900,7056,11025,15876,19600,28224,44100,53361,63504,74529,99225,112896,127449,159201,176400,213444,254016,298116,396900,480249,509796,636804,670761,705600,853776,1016064,1147041,1192464,1334025,1432809,1587600,1863225,1920996,2039184,2547216,2683044,2822400,3186225,3415104,3980025,4588164,4769856,5336100,5731236,7452900,8156736,9018009,10188864,12744900,13660416,15421329,15920100,19079424,19263321,21344400,21538881,26904969,29811600,32626944,40755456,46009089,50979600,63680400]
theorem cover21 : ∀ i j : Fin 20, i ≠ j → (acRoot 20 i j)^2 ∈ support21 := by decide +kernel

theorem byProducts
    (h36 : Nat.ble (acLow 20 36) (acHigh 20 36) = true)
    (h196 : Nat.ble (acLow 20 196) (acHigh 20 196) = true)
    (h441 : Nat.ble (acLow 20 441) (acHigh 20 441) = true)
    (h784 : Nat.ble (acLow 20 784) (acHigh 20 784) = true)
    (h1225 : Nat.ble (acLow 20 1225) (acHigh 20 1225) = true)
    (h1764 : Nat.ble (acLow 20 1764) (acHigh 20 1764) = true)
    (h3969 : Nat.ble (acLow 20 3969) (acHigh 20 3969) = true)
    (h4900 : Nat.ble (acLow 20 4900) (acHigh 20 4900) = true)
    (h7056 : Nat.ble (acLow 20 7056) (acHigh 20 7056) = true)
    (h11025 : Nat.ble (acLow 20 11025) (acHigh 20 11025) = true)
    (h15876 : Nat.ble (acLow 20 15876) (acHigh 20 15876) = true)
    (h19600 : Nat.ble (acLow 20 19600) (acHigh 20 19600) = true)
    (h28224 : Nat.ble (acLow 20 28224) (acHigh 20 28224) = true)
    (h44100 : Nat.ble (acLow 20 44100) (acHigh 20 44100) = true)
    (h53361 : Nat.ble (acLow 20 53361) (acHigh 20 53361) = true)
    (h63504 : Nat.ble (acLow 20 63504) (acHigh 20 63504) = true)
    (h74529 : Nat.ble (acLow 20 74529) (acHigh 20 74529) = true)
    (h99225 : Nat.ble (acLow 20 99225) (acHigh 20 99225) = true)
    (h112896 : Nat.ble (acLow 20 112896) (acHigh 20 112896) = true)
    (h127449 : Nat.ble (acLow 20 127449) (acHigh 20 127449) = true)
    (h159201 : Nat.ble (acLow 20 159201) (acHigh 20 159201) = true)
    (h176400 : Nat.ble (acLow 20 176400) (acHigh 20 176400) = true)
    (h213444 : Nat.ble (acLow 20 213444) (acHigh 20 213444) = true)
    (h254016 : Nat.ble (acLow 20 254016) (acHigh 20 254016) = true)
    (h298116 : Nat.ble (acLow 20 298116) (acHigh 20 298116) = true)
    (h396900 : Nat.ble (acLow 20 396900) (acHigh 20 396900) = true)
    (h480249 : Nat.ble (acLow 20 480249) (acHigh 20 480249) = true)
    (h509796 : Nat.ble (acLow 20 509796) (acHigh 20 509796) = true)
    (h636804 : Nat.ble (acLow 20 636804) (acHigh 20 636804) = true)
    (h670761 : Nat.ble (acLow 20 670761) (acHigh 20 670761) = true)
    (h705600 : Nat.ble (acLow 20 705600) (acHigh 20 705600) = true)
    (h853776 : Nat.ble (acLow 20 853776) (acHigh 20 853776) = true)
    (h1016064 : Nat.ble (acLow 20 1016064) (acHigh 20 1016064) = true)
    (h1147041 : Nat.ble (acLow 20 1147041) (acHigh 20 1147041) = true)
    (h1192464 : Nat.ble (acLow 20 1192464) (acHigh 20 1192464) = true)
    (h1334025 : Nat.ble (acLow 20 1334025) (acHigh 20 1334025) = true)
    (h1432809 : Nat.ble (acLow 20 1432809) (acHigh 20 1432809) = true)
    (h1587600 : Nat.ble (acLow 20 1587600) (acHigh 20 1587600) = true)
    (h1863225 : Nat.ble (acLow 20 1863225) (acHigh 20 1863225) = true)
    (h1920996 : Nat.ble (acLow 20 1920996) (acHigh 20 1920996) = true)
    (h2039184 : Nat.ble (acLow 20 2039184) (acHigh 20 2039184) = true)
    (h2547216 : Nat.ble (acLow 20 2547216) (acHigh 20 2547216) = true)
    (h2683044 : Nat.ble (acLow 20 2683044) (acHigh 20 2683044) = true)
    (h2822400 : Nat.ble (acLow 20 2822400) (acHigh 20 2822400) = true)
    (h3186225 : Nat.ble (acLow 20 3186225) (acHigh 20 3186225) = true)
    (h3415104 : Nat.ble (acLow 20 3415104) (acHigh 20 3415104) = true)
    (h3980025 : Nat.ble (acLow 20 3980025) (acHigh 20 3980025) = true)
    (h4588164 : Nat.ble (acLow 20 4588164) (acHigh 20 4588164) = true)
    (h4769856 : Nat.ble (acLow 20 4769856) (acHigh 20 4769856) = true)
    (h5336100 : Nat.ble (acLow 20 5336100) (acHigh 20 5336100) = true)
    (h5731236 : Nat.ble (acLow 20 5731236) (acHigh 20 5731236) = true)
    (h7452900 : Nat.ble (acLow 20 7452900) (acHigh 20 7452900) = true)
    (h8156736 : Nat.ble (acLow 20 8156736) (acHigh 20 8156736) = true)
    (h9018009 : Nat.ble (acLow 20 9018009) (acHigh 20 9018009) = true)
    (h10188864 : Nat.ble (acLow 20 10188864) (acHigh 20 10188864) = true)
    (h12744900 : Nat.ble (acLow 20 12744900) (acHigh 20 12744900) = true)
    (h13660416 : Nat.ble (acLow 20 13660416) (acHigh 20 13660416) = true)
    (h15421329 : Nat.ble (acLow 20 15421329) (acHigh 20 15421329) = true)
    (h15920100 : Nat.ble (acLow 20 15920100) (acHigh 20 15920100) = true)
    (h19079424 : Nat.ble (acLow 20 19079424) (acHigh 20 19079424) = true)
    (h19263321 : Nat.ble (acLow 20 19263321) (acHigh 20 19263321) = true)
    (h21344400 : Nat.ble (acLow 20 21344400) (acHigh 20 21344400) = true)
    (h21538881 : Nat.ble (acLow 20 21538881) (acHigh 20 21538881) = true)
    (h26904969 : Nat.ble (acLow 20 26904969) (acHigh 20 26904969) = true)
    (h29811600 : Nat.ble (acLow 20 29811600) (acHigh 20 29811600) = true)
    (h32626944 : Nat.ble (acLow 20 32626944) (acHigh 20 32626944) = true)
    (h40755456 : Nat.ble (acLow 20 40755456) (acHigh 20 40755456) = true)
    (h46009089 : Nat.ble (acLow 20 46009089) (acHigh 20 46009089) = true)
    (h50979600 : Nat.ble (acLow 20 50979600) (acHigh 20 50979600) = true)
    (h63680400 : Nat.ble (acLow 20 63680400) (acHigh 20 63680400) = true)
    {a : ℝ} (ha : 0 < a) : 1 < nScore a 21 := by
  rcases le_total 32 a with h|h
  · exact above21 h
  refine allFromKnot (by decide) ?_ ha h (above21 le_rfl)
  intro d hd
  change d ∈ acXs 20 at hd
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hd
  have H := cover21 i j (mem_filter.mp hij).2
  simp only [support21,List.mem_cons,List.not_mem_nil,or_false] at H
  change acLow 20 ((acRoot 20 i j)^2) ≤ acHigh 20 ((acRoot 20 i j)^2)
  generalize (acRoot 20 i j)^2 = e at H ⊢
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Nat.ble_eq.mp h36
  · exact Nat.ble_eq.mp h196
  · exact Nat.ble_eq.mp h441
  · exact Nat.ble_eq.mp h784
  · exact Nat.ble_eq.mp h1225
  · exact Nat.ble_eq.mp h1764
  · exact Nat.ble_eq.mp h3969
  · exact Nat.ble_eq.mp h4900
  · exact Nat.ble_eq.mp h7056
  · exact Nat.ble_eq.mp h11025
  · exact Nat.ble_eq.mp h15876
  · exact Nat.ble_eq.mp h19600
  · exact Nat.ble_eq.mp h28224
  · exact Nat.ble_eq.mp h44100
  · exact Nat.ble_eq.mp h53361
  · exact Nat.ble_eq.mp h63504
  · exact Nat.ble_eq.mp h74529
  · exact Nat.ble_eq.mp h99225
  · exact Nat.ble_eq.mp h112896
  · exact Nat.ble_eq.mp h127449
  · exact Nat.ble_eq.mp h159201
  · exact Nat.ble_eq.mp h176400
  · exact Nat.ble_eq.mp h213444
  · exact Nat.ble_eq.mp h254016
  · exact Nat.ble_eq.mp h298116
  · exact Nat.ble_eq.mp h396900
  · exact Nat.ble_eq.mp h480249
  · exact Nat.ble_eq.mp h509796
  · exact Nat.ble_eq.mp h636804
  · exact Nat.ble_eq.mp h670761
  · exact Nat.ble_eq.mp h705600
  · exact Nat.ble_eq.mp h853776
  · exact Nat.ble_eq.mp h1016064
  · exact Nat.ble_eq.mp h1147041
  · exact Nat.ble_eq.mp h1192464
  · exact Nat.ble_eq.mp h1334025
  · exact Nat.ble_eq.mp h1432809
  · exact Nat.ble_eq.mp h1587600
  · exact Nat.ble_eq.mp h1863225
  · exact Nat.ble_eq.mp h1920996
  · exact Nat.ble_eq.mp h2039184
  · exact Nat.ble_eq.mp h2547216
  · exact Nat.ble_eq.mp h2683044
  · exact Nat.ble_eq.mp h2822400
  · exact Nat.ble_eq.mp h3186225
  · exact Nat.ble_eq.mp h3415104
  · exact Nat.ble_eq.mp h3980025
  · exact Nat.ble_eq.mp h4588164
  · exact Nat.ble_eq.mp h4769856
  · exact Nat.ble_eq.mp h5336100
  · exact Nat.ble_eq.mp h5731236
  · exact Nat.ble_eq.mp h7452900
  · exact Nat.ble_eq.mp h8156736
  · exact Nat.ble_eq.mp h9018009
  · exact Nat.ble_eq.mp h10188864
  · exact Nat.ble_eq.mp h12744900
  · exact Nat.ble_eq.mp h13660416
  · exact Nat.ble_eq.mp h15421329
  · exact Nat.ble_eq.mp h15920100
  · exact Nat.ble_eq.mp h19079424
  · exact Nat.ble_eq.mp h19263321
  · exact Nat.ble_eq.mp h21344400
  · exact Nat.ble_eq.mp h21538881
  · exact Nat.ble_eq.mp h26904969
  · exact Nat.ble_eq.mp h29811600
  · exact Nat.ble_eq.mp h32626944
  · exact Nat.ble_eq.mp h40755456
  · exact Nat.ble_eq.mp h46009089
  · exact Nat.ble_eq.mp h50979600
  · exact Nat.ble_eq.mp h63680400
#print axioms byProducts
end Pairing.Work.Growth.AX

