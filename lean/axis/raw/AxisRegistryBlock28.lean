import AxisRegistryBase
import AxisRawProof28
import LayerChecks28
import LayerGates28
set_option maxRecDepth 100000
namespace Bohr135.Axis.Raw.Batch28
def entry0 : Entry := ⟨487197105304695557406588928,487801568214502871993942016,38588359182701598689538,20676278111009435877747009,128477347238304004237124351,2163468463752333032904806,controls[0]?.getD #[],stat0⟩
theorem verified0 : entry0.Verified := ⟨row0,stat0_valid,gap0,fun _ => error0⟩
def entry1 : Entry := ⟨487801568214502871993942016,488406031124310186581295104,54191991940374904432527,20662395675585670383924094,129727730436865214696116607,2170914289695724276835778,controls[1]?.getD #[],stat1⟩
theorem verified1 : entry1.Verified := ⟨row1,stat1_valid,gap1,fun _ => error1⟩
def entry2 : Entry := ⟨488406031124310186581295104,489010494034117501168648192,69980840957981619724038,20648440259840937809960345,130977105415829877671405895,2178401932212307658993015,controls[2]?.getD #[],stat2⟩
theorem verified2 : entry2.Verified := ⟨row2,stat2_valid,gap2,fun _ => error2⟩
def entry3 : Entry := ⟨489010494034117501168648192,489614956943924815756001280,85954533932036469885248,20634412083812890585705452,132225679611223121415372578,2185931680648222911178966,controls[3]?.getD #[],stat3⟩
theorem verified3 : entry3.Verified := ⟨row3,stat3_valid,gap3,fun _ => error3⟩
def entry4 : Entry := ⟨489614956943924815756001280,490219419853732130343354368,102112699491675634237597,20620311367741258673165873,133473440053365384879428796,2193503826730942888184210,controls[4]?.getD #[],stat4⟩
theorem verified4 : entry4.Verified := ⟨row4,stat4_valid,gap4,fun _ => error4⟩
def entry5 : Entry := ⟨490219419853732130343354368,490823882763539444930707456,118454967199003978340006,20606138332065079515218646,134720504058113835494620440,2201118664591600588439148,controls[5]?.getD #[],stat5⟩
theorem verified5 : entry5.Verified := ⟨row5,stat5_valid,gap5,fun _ => error5⟩
def entry6 : Entry := ⟨490823882763539444930707456,491428345673346759518060544,134980967549396824734994,0,0,0,controls[6]?.getD #[],stat6⟩
theorem verified6 : entry6.Verified := ⟨row6,stat6_valid,gap6,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry7 : Entry := ⟨491428345673346759518060544,492032808583154074105413632,151690331971755162526935,0,0,0,controls[7]?.getD #[],stat7⟩
theorem verified7 : entry7.Verified := ⟨row7,stat7_valid,gap7,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry8 : Entry := ⟨492032808583154074105413632,492637271492961388692766720,168582692828713193340865,0,0,0,controls[8]?.getD #[],stat8⟩
theorem verified8 : entry8.Verified := ⟨row8,stat8_valid,gap8,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry9 : Entry := ⟨492637271492961388692766720,493241734402768703280119808,185657683416797109911417,0,0,0,controls[9]?.getD #[],stat9⟩
theorem verified9 : entry9.Verified := ⟨row9,stat9_valid,gap9,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry10 : Entry := ⟨493241734402768703280119808,493846197312576017867472896,202914937966534003737559,0,0,0,controls[10]?.getD #[],stat10⟩
theorem verified10 : entry10.Verified := ⟨row10,stat10_valid,gap10,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry11 : Entry := ⟨493846197312576017867472896,494450660222383332454825984,220354091642509799915718,0,0,0,controls[11]?.getD #[],stat11⟩
theorem verified11 : entry11.Verified := ⟨row11,stat11_valid,gap11,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry12 : Entry := ⟨494450660222383332454825984,495055123132190647042179072,237974780543375120435542,0,0,0,controls[12]?.getD #[],stat12⟩
theorem verified12 : entry12.Verified := ⟨row12,stat12_valid,gap12,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry13 : Entry := ⟨495055123132190647042179072,495659586041997961629532160,255776641701797981890213,0,0,0,controls[13]?.getD #[],stat13⟩
theorem verified13 : entry13.Verified := ⟨row13,stat13_valid,gap13,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry14 : Entry := ⟨495659586041997961629532160,496264048951805276216885248,273759313084362239715507,0,0,0,controls[14]?.getD #[],stat14⟩
theorem verified14 : entry14.Verified := ⟨row14,stat14_valid,gap14,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry15 : Entry := ⟨496264048951805276216885248,496868511861612590804238336,291922433591410698725416,0,0,0,controls[15]?.getD #[],stat15⟩
theorem verified15 : entry15.Verified := ⟨row15,stat15_valid,gap15,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry16 : Entry := ⟨496868511861612590804238336,497472974771419905391591424,310265643056831818850350,0,0,0,controls[16]?.getD #[],stat16⟩
theorem verified16 : entry16.Verified := ⟨row16,stat16_valid,gap16,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry17 : Entry := ⟨497472974771419905391591424,498077437681227219978944512,328788582247788955598895,0,0,0,controls[17]?.getD #[],stat17⟩
theorem verified17 : entry17.Verified := ⟨row17,stat17_valid,gap17,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry18 : Entry := ⟨498077437681227219978944512,498681900591034534566297600,347490892864391086844076,0,0,0,controls[18]?.getD #[],stat18⟩
theorem verified18 : entry18.Verified := ⟨row18,stat18_valid,gap18,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry19 : Entry := ⟨498681900591034534566297600,499286363500841849153650688,366372217539303991067414,0,0,0,controls[19]?.getD #[],stat19⟩
theorem verified19 : entry19.Verified := ⟨row19,stat19_valid,gap19,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def block : List VerifiedEntry := [⟨entry0,verified0⟩,⟨entry1,verified1⟩,⟨entry2,verified2⟩,⟨entry3,verified3⟩,⟨entry4,verified4⟩,⟨entry5,verified5⟩,⟨entry6,verified6⟩,⟨entry7,verified7⟩,⟨entry8,verified8⟩,⟨entry9,verified9⟩,⟨entry10,verified10⟩,⟨entry11,verified11⟩,⟨entry12,verified12⟩,⟨entry13,verified13⟩,⟨entry14,verified14⟩,⟨entry15,verified15⟩,⟨entry16,verified16⟩,⟨entry17,verified17⟩,⟨entry18,verified18⟩,⟨entry19,verified19⟩]
end Bohr135.Axis.Raw.Batch28
