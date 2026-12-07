import SwapOrbitRepresentatives
import ZSwap00Valid
import ZSwap01Valid
import ZSwap03Valid
import ZSwap04Valid
import ZSwap07Valid
import ZSwap08Valid
import ZSwap09Valid
import ZSwap12Valid
import ZSwap13Valid
import ZSwap14Valid
import ZSwap18Valid
import ZSwap19Valid
import ZSwap20Valid
import ZSwap21Valid
import ZSwap25Valid
import ZSwap26Valid
import ZSwap27Valid
import ZSwap28Valid
import ZSwap33Valid
import ZSwap34Valid
import ZSwap35Valid
import ZSwap36Valid
import ZSwap37Valid
import ZSwap42Valid
import ZSwap43Valid
import ZSwap44Valid
import ZSwap45Valid
import ZSwap46Valid
import ZSwap52Valid
import ZSwap53Valid
import ZSwap54Valid
import ZSwap55Valid
import ZSwap56Valid
import ZSwap57Valid
import ZSwap63Valid

namespace BidiscBohr.Certificate.Frozen

theorem verified_ZInvariant : ZInvariant := by
  apply from_representatives
  intro q hq
  match q with
  | ⟨0, _⟩ => exact orbit_of_words 0 ZSwap00.a ZSwap00.b ZSwap00.sourceRows ZSwap00.elements
  | ⟨1, _⟩ => exact orbit_of_words 1 ZSwap01.a ZSwap01.b ZSwap01.sourceRows ZSwap01.elements
  | ⟨3, _⟩ => exact orbit_of_words 3 ZSwap03.a ZSwap03.b ZSwap03.sourceRows ZSwap03.elements
  | ⟨4, _⟩ => exact orbit_of_words 4 ZSwap04.a ZSwap04.b ZSwap04.sourceRows ZSwap04.elements
  | ⟨7, _⟩ => exact orbit_of_words 7 ZSwap07.a ZSwap07.b ZSwap07.sourceRows ZSwap07.elements
  | ⟨8, _⟩ => exact orbit_of_words 8 ZSwap08.a ZSwap08.b ZSwap08.sourceRows ZSwap08.elements
  | ⟨9, _⟩ => exact orbit_of_words 9 ZSwap09.a ZSwap09.b ZSwap09.sourceRows ZSwap09.elements
  | ⟨12, _⟩ => exact orbit_of_words 12 ZSwap12.a ZSwap12.b ZSwap12.sourceRows ZSwap12.elements
  | ⟨13, _⟩ => exact orbit_of_words 13 ZSwap13.a ZSwap13.b ZSwap13.sourceRows ZSwap13.elements
  | ⟨14, _⟩ => exact orbit_of_words 14 ZSwap14.a ZSwap14.b ZSwap14.sourceRows ZSwap14.elements
  | ⟨18, _⟩ => exact orbit_of_words 18 ZSwap18.a ZSwap18.b ZSwap18.sourceRows ZSwap18.elements
  | ⟨19, _⟩ => exact orbit_of_words 19 ZSwap19.a ZSwap19.b ZSwap19.sourceRows ZSwap19.elements
  | ⟨20, _⟩ => exact orbit_of_words 20 ZSwap20.a ZSwap20.b ZSwap20.sourceRows ZSwap20.elements
  | ⟨21, _⟩ => exact orbit_of_words 21 ZSwap21.a ZSwap21.b ZSwap21.sourceRows ZSwap21.elements
  | ⟨25, _⟩ => exact orbit_of_words 25 ZSwap25.a ZSwap25.b ZSwap25.sourceRows ZSwap25.elements
  | ⟨26, _⟩ => exact orbit_of_words 26 ZSwap26.a ZSwap26.b ZSwap26.sourceRows ZSwap26.elements
  | ⟨27, _⟩ => exact orbit_of_words 27 ZSwap27.a ZSwap27.b ZSwap27.sourceRows ZSwap27.elements
  | ⟨28, _⟩ => exact orbit_of_words 28 ZSwap28.a ZSwap28.b ZSwap28.sourceRows ZSwap28.elements
  | ⟨33, _⟩ => exact orbit_of_words 33 ZSwap33.a ZSwap33.b ZSwap33.sourceRows ZSwap33.elements
  | ⟨34, _⟩ => exact orbit_of_words 34 ZSwap34.a ZSwap34.b ZSwap34.sourceRows ZSwap34.elements
  | ⟨35, _⟩ => exact orbit_of_words 35 ZSwap35.a ZSwap35.b ZSwap35.sourceRows ZSwap35.elements
  | ⟨36, _⟩ => exact orbit_of_words 36 ZSwap36.a ZSwap36.b ZSwap36.sourceRows ZSwap36.elements
  | ⟨37, _⟩ => exact orbit_of_words 37 ZSwap37.a ZSwap37.b ZSwap37.sourceRows ZSwap37.elements
  | ⟨42, _⟩ => exact orbit_of_words 42 ZSwap42.a ZSwap42.b ZSwap42.sourceRows ZSwap42.elements
  | ⟨43, _⟩ => exact orbit_of_words 43 ZSwap43.a ZSwap43.b ZSwap43.sourceRows ZSwap43.elements
  | ⟨44, _⟩ => exact orbit_of_words 44 ZSwap44.a ZSwap44.b ZSwap44.sourceRows ZSwap44.elements
  | ⟨45, _⟩ => exact orbit_of_words 45 ZSwap45.a ZSwap45.b ZSwap45.sourceRows ZSwap45.elements
  | ⟨46, _⟩ => exact orbit_of_words 46 ZSwap46.a ZSwap46.b ZSwap46.sourceRows ZSwap46.elements
  | ⟨52, _⟩ => exact orbit_of_words 52 ZSwap52.a ZSwap52.b ZSwap52.sourceRows ZSwap52.elements
  | ⟨53, _⟩ => exact orbit_of_words 53 ZSwap53.a ZSwap53.b ZSwap53.sourceRows ZSwap53.elements
  | ⟨54, _⟩ => exact orbit_of_words 54 ZSwap54.a ZSwap54.b ZSwap54.sourceRows ZSwap54.elements
  | ⟨55, _⟩ => exact orbit_of_words 55 ZSwap55.a ZSwap55.b ZSwap55.sourceRows ZSwap55.elements
  | ⟨56, _⟩ => exact orbit_of_words 56 ZSwap56.a ZSwap56.b ZSwap56.sourceRows ZSwap56.elements
  | ⟨57, _⟩ => exact orbit_of_words 57 ZSwap57.a ZSwap57.b ZSwap57.sourceRows ZSwap57.elements
  | ⟨63, _⟩ => exact orbit_of_words 63 ZSwap63.a ZSwap63.b ZSwap63.sourceRows ZSwap63.elements
  | ⟨2, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨15, _⟩ | ⟨16, _⟩ | ⟨17, _⟩
  | ⟨22, _⟩ | ⟨23, _⟩ | ⟨24, _⟩ | ⟨29, _⟩ | ⟨30, _⟩ | ⟨31, _⟩ | ⟨32, _⟩
  | ⟨38, _⟩ | ⟨39, _⟩ | ⟨40, _⟩ | ⟨41, _⟩ | ⟨47, _⟩ | ⟨48, _⟩ | ⟨49, _⟩ | ⟨50, _⟩ | ⟨51, _⟩
  | ⟨58, _⟩ | ⟨59, _⟩ | ⟨60, _⟩ | ⟨61, _⟩ | ⟨62, _⟩ =>
    exact absurd hq (by decide +revert)
  | ⟨k + 64, h⟩ => omega

#print axioms verified_ZInvariant
end BidiscBohr.Certificate.Frozen
