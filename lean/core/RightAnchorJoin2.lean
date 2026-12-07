import RightAnchorJoin1

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace BidiscBohr.Anchor.Right

theorem get48 : getRow rows 48 = row48 := getRow_of_fn rowAt 48 161 (by decide)
theorem prefix49 : CheckedPrefix (rowOK par rows) (rowSum rows) 49 99999999999999999999999944047803558036019682940912942081268041975165481547036418 :=
  prefix_succ (rowOK par rows) (rowSum rows) 48 99999999999999999999999816561103497870160195838012274151129660982117309371439348 127486700060165859487102900667930138380993048172175597070 prefix48
    (checked_from_rows par rows 48 row48 row47 row46 get48 get47 get46 (directOK_of_stream par 48 row48 row47 row46 (by decide) rfl rfl rfl ((streamOK_kernel par 48 row48 row47 row46).trans localOK48)))
    (sum_from_row rows 48 row48 127486700060165859487102900667930138380993048172175597070 get48 rfl localSum48)
theorem get49 : getRow rows 49 = row49 := getRow_of_fn rowAt 49 161 (by decide)
theorem prefix50 : CheckedPrefix (rowOK par rows) (rowSum rows) 50 99999999999999999999999982923078514710553647248271995142571054223115577782959464 :=
  prefix_succ (rowOK par rows) (rowSum rows) 49 99999999999999999999999944047803558036019682940912942081268041975165481547036418 38875274956674533964307359053061303012247950096235923046 prefix49
    (checked_from_rows par rows 49 row49 row48 row47 get49 get48 get47 (directOK_of_stream par 49 row49 row48 row47 (by decide) rfl rfl rfl ((streamOK_kernel par 49 row49 row48 row47).trans localOK49)))
    (sum_from_row rows 49 row49 38875274956674533964307359053061303012247950096235923046 get49 rfl localSum49)
theorem get50 : getRow rows 50 = row50 := getRow_of_fn rowAt 50 161 (by decide)
theorem prefix51 : CheckedPrefix (rowOK par rows) (rowSum rows) 51 99999999999999999999999994776229598001323866709668476750677571702973063246215380 :=
  prefix_succ (rowOK par rows) (rowSum rows) 50 99999999999999999999999982923078514710553647248271995142571054223115577782959464 11853151083290770219461396481608106517479857485463255916 prefix50
    (checked_from_rows par rows 50 row50 row49 row48 get50 get49 get48 (directOK_of_stream par 50 row50 row49 row48 (by decide) rfl rfl rfl ((streamOK_kernel par 50 row50 row49 row48).trans localOK50)))
    (sum_from_row rows 50 row50 11853151083290770219461396481608106517479857485463255916 get50 rfl localSum50)
theorem get51 : getRow rows 51 = row51 := getRow_of_fn rowAt 51 161 (by decide)
theorem prefix52 : CheckedPrefix (rowOK par rows) (rowSum rows) 52 99999999999999999999999998399373163633403571253512415897798829347415047314619826 :=
  prefix_succ (rowOK par rows) (rowSum rows) 51 99999999999999999999999994776229598001323866709668476750677571702973063246215380 3623143565632079704543843939147121257644441984068404446 prefix51
    (checked_from_rows par rows 51 row51 row50 row49 get51 get50 get49 (directOK_of_stream par 51 row51 row50 row49 (by decide) rfl rfl rfl ((streamOK_kernel par 51 row51 row50 row49).trans localOK51)))
    (sum_from_row rows 51 row51 3623143565632079704543843939147121257644441984068404446 get51 rfl localSum51)
theorem get52 : getRow rows 52 = row52 := getRow_of_fn rowAt 52 161 (by decide)
theorem prefix53 : CheckedPrefix (rowOK par rows) (rowSum rows) 53 99999999999999999999999999509827933501736379699962654362456324795075093412247667 :=
  prefix_succ (rowOK par rows) (rowSum rows) 52 99999999999999999999999998399373163633403571253512415897798829347415047314619826 1110454769868332808446450238464657495447660046097627841 prefix52
    (checked_from_rows par rows 52 row52 row51 row50 get52 get51 get50 (directOK_of_stream par 52 row52 row51 row50 (by decide) rfl rfl rfl ((streamOK_kernel par 52 row52 row51 row50).trans localOK52)))
    (sum_from_row rows 52 row52 1110454769868332808446450238464657495447660046097627841 get52 rfl localSum52)
theorem get53 : getRow rows 53 = row53 := getRow_of_fn rowAt 53 161 (by decide)
theorem prefix54 : CheckedPrefix (rowOK par rows) (rowSum rows) 54 99999999999999999999999999850230814353871326991698098090104821360143837700714905 :=
  prefix_succ (rowOK par rows) (rowSum rows) 53 99999999999999999999999999509827933501736379699962654362456324795075093412247667 340402880852134947291735443727648496565068744288467238 prefix53
    (checked_from_rows par rows 53 row53 row52 row51 get53 get52 get51 (directOK_of_stream par 53 row53 row52 row51 (by decide) rfl rfl rfl ((streamOK_kernel par 53 row53 row52 row51).trans localOK53)))
    (sum_from_row rows 53 row53 340402880852134947291735443727648496565068744288467238 get53 rfl localSum53)
theorem get54 : getRow rows 54 = row54 := getRow_of_fn rowAt 54 161 (by decide)
theorem prefix55 : CheckedPrefix (rowOK par rows) (rowSum rows) 55 99999999999999999999999999954342071321773655663331334349721277657292668447295051 :=
  prefix_succ (rowOK par rows) (rowSum rows) 54 99999999999999999999999999850230814353871326991698098090104821360143837700714905 104111256967902328671633236259616456297148830746580146 prefix54
    (checked_from_rows par rows 54 row54 row53 row52 get54 get53 get52 (directOK_of_stream par 54 row54 row53 row52 (by decide) rfl rfl rfl ((streamOK_kernel par 54 row54 row53 row52).trans localOK54)))
    (sum_from_row rows 54 row54 104111256967902328671633236259616456297148830746580146 get54 rfl localSum54)
theorem get55 : getRow rows 55 = row55 := getRow_of_fn rowAt 55 161 (by decide)
theorem prefix56 : CheckedPrefix (rowOK par rows) (rowSum rows) 56 99999999999999999999999999986092468960969503349543793718387105814574554597570299 :=
  prefix_succ (rowOK par rows) (rowSum rows) 55 99999999999999999999999999954342071321773655663331334349721277657292668447295051 31750397639195847686212459368665828157281886150275248 prefix55
    (checked_from_rows par rows 55 row55 row54 row53 get55 get54 get53 (directOK_of_stream par 55 row55 row54 row53 (by decide) rfl rfl rfl ((streamOK_kernel par 55 row55 row54 row53).trans localOK55)))
    (sum_from_row rows 55 row55 31750397639195847686212459368665828157281886150275248 get55 rfl localSum55)
theorem get56 : getRow rows 56 = row56 := getRow_of_fn rowAt 56 161 (by decide)
theorem prefix57 : CheckedPrefix (rowOK par rows) (rowSum rows) 57 99999999999999999999999999995760587234078221043817541333574747141163685856187329 :=
  prefix_succ (rowOK par rows) (rowSum rows) 56 99999999999999999999999999986092468960969503349543793718387105814574554597570299 9668118273108717694273747615187641326589131258617030 prefix56
    (checked_from_rows par rows 56 row56 row55 row54 get56 get55 get54 (directOK_of_stream par 56 row56 row55 row54 (by decide) rfl rfl rfl ((streamOK_kernel par 56 row56 row55 row54).trans localOK56)))
    (sum_from_row rows 56 row56 9668118273108717694273747615187641326589131258617030 get56 rfl localSum56)
theorem get57 : getRow rows 57 = row57 := getRow_of_fn rowAt 57 161 (by decide)
theorem prefix58 : CheckedPrefix (rowOK par rows) (rowSum rows) 58 99999999999999999999999999998705901270758965131936484907924995770286053576696571 :=
  prefix_succ (rowOK par rows) (rowSum rows) 57 99999999999999999999999999995760587234078221043817541333574747141163685856187329 2945314036680744088118943574350248629122367720509242 prefix57
    (checked_from_rows par rows 57 row57 row56 row55 get57 get56 get55 (directOK_of_stream par 57 row57 row56 row55 (by decide) rfl rfl rfl ((streamOK_kernel par 57 row57 row56 row55).trans localOK57)))
    (sum_from_row rows 57 row57 2945314036680744088118943574350248629122367720509242 get57 rfl localSum57)
theorem get58 : getRow rows 58 = row58 := getRow_of_fn rowAt 58 161 (by decide)
theorem prefix59 : CheckedPrefix (rowOK par rows) (rowSum rows) 59 99999999999999999999999999999604501668134122452731238544832382503614476269013653 :=
  prefix_succ (rowOK par rows) (rowSum rows) 58 99999999999999999999999999998705901270758965131936484907924995770286053576696571 898600397375157320794753636907386733328422692317082 prefix58
    (checked_from_rows par rows 58 row58 row57 row56 get58 get57 get56 (directOK_of_stream par 58 row58 row57 row56 (by decide) rfl rfl rfl ((streamOK_kernel par 58 row58 row57 row56).trans localOK58)))
    (sum_from_row rows 58 row58 898600397375157320794753636907386733328422692317082 get58 rfl localSum58)
theorem get59 : getRow rows 59 = row59 := getRow_of_fn rowAt 59 161 (by decide)
theorem prefix60 : CheckedPrefix (rowOK par rows) (rowSum rows) 60 99999999999999999999999999999879044378080188006044590144249145181294986417786671 :=
  prefix_succ (rowOK par rows) (rowSum rows) 59 99999999999999999999999999999604501668134122452731238544832382503614476269013653 274542709946065553313351599416762677680510148773018 prefix59
    (checked_from_rows par rows 59 row59 row58 row57 get59 get58 get57 (directOK_of_stream par 59 row59 row58 row57 (by decide) rfl rfl rfl ((streamOK_kernel par 59 row59 row58 row57).trans localOK59)))
    (sum_from_row rows 59 row59 274542709946065553313351599416762677680510148773018 get59 rfl localSum59)
theorem get60 : getRow rows 60 = row60 := getRow_of_fn rowAt 60 161 (by decide)
theorem prefix61 : CheckedPrefix (rowOK par rows) (rowSum rows) 61 99999999999999999999999999999963014174040667733372587195084096774751490495690100 :=
  prefix_succ (rowOK par rows) (rowSum rows) 60 99999999999999999999999999999879044378080188006044590144249145181294986417786671 83969795960479727327997050834951593456504077903429 prefix60
    (checked_from_rows par rows 60 row60 row59 row58 get60 get59 get58 (directOK_of_stream par 60 row60 row59 row58 (by decide) rfl rfl rfl ((streamOK_kernel par 60 row60 row59 row58).trans localOK60)))
    (sum_from_row rows 60 row60 83969795960479727327997050834951593456504077903429 get60 rfl localSum60)
theorem get61 : getRow rows 61 = row61 := getRow_of_fn rowAt 61 161 (by decide)
theorem prefix62 : CheckedPrefix (rowOK par rows) (rowSum rows) 62 99999999999999999999999999999988709290617227009939402041164621405786490861940042 :=
  prefix_succ (rowOK par rows) (rowSum rows) 61 99999999999999999999999999999963014174040667733372587195084096774751490495690100 25695116576559276566814846080524631035000366249942 prefix61
    (checked_from_rows par rows 61 row61 row60 row59 get61 get60 get59 (directOK_of_stream par 61 row61 row60 row59 (by decide) rfl rfl rfl ((streamOK_kernel par 61 row61 row60 row59).trans localOK61)))
    (sum_from_row rows 61 row61 25695116576559276566814846080524631035000366249942 get61 rfl localSum61)
theorem get62 : getRow rows 62 = row62 := getRow_of_fn rowAt 62 161 (by decide)
theorem prefix63 : CheckedPrefix (rowOK par rows) (rowSum rows) 63 99999999999999999999999999999996561563688060455802465863904724466923864106872275 :=
  prefix_succ (rowOK par rows) (rowSum rows) 62 99999999999999999999999999999988709290617227009939402041164621405786490861940042 7852273070833445863063822740103061137373244932233 prefix62
    (checked_from_rows par rows 62 row62 row61 row60 get62 get61 get60 (directOK_of_stream par 62 row62 row61 row60 (by decide) rfl rfl rfl ((streamOK_kernel par 62 row62 row61 row60).trans localOK62)))
    (sum_from_row rows 62 row62 7852273070833445863063822740103061137373244932233 get62 rfl localSum62)
theorem get63 : getRow rows 63 = row63 := getRow_of_fn rowAt 63 161 (by decide)
theorem prefix64 : CheckedPrefix (rowOK par rows) (rowSum rows) 64 99999999999999999999999999999998954162464144903366790016331348103626264673688247 :=
  prefix_succ (rowOK par rows) (rowSum rows) 63 99999999999999999999999999999996561563688060455802465863904724466923864106872275 2392598776084447564324152426623636702400566815972 prefix63
    (checked_from_rows par rows 63 row63 row62 row61 get63 get62 get61 (directOK_of_stream par 63 row63 row62 row61 (by decide) rfl rfl rfl ((streamOK_kernel par 63 row63 row62 row61).trans localOK63)))
    (sum_from_row rows 63 row63 2392598776084447564324152426623636702400566815972 get63 rfl localSum63)
theorem get64 : getRow rows 64 = row64 := getRow_of_fn rowAt 64 161 (by decide)
theorem prefix65 : CheckedPrefix (rowOK par rows) (rowSum rows) 65 99999999999999999999999999999999681586950154990772591318649332497752042353641881 :=
  prefix_succ (rowOK par rows) (rowSum rows) 64 99999999999999999999999999999998954162464144903366790016331348103626264673688247 727424486010087405801302317984394125777679953634 prefix64
    (checked_from_rows par rows 64 row64 row63 row62 get64 get63 get62 (directOK_of_stream par 64 row64 row63 row62 (by decide) rfl rfl rfl ((streamOK_kernel par 64 row64 row63 row62).trans localOK64)))
    (sum_from_row rows 64 row64 727424486010087405801302317984394125777679953634 get64 rfl localSum64)
theorem get65 : getRow rows 65 = row65 := getRow_of_fn rowAt 65 161 (by decide)
theorem prefix66 : CheckedPrefix (rowOK par rows) (rowSum rows) 66 99999999999999999999999999999999902837227446266110472697976104160396710775230509 :=
  prefix_succ (rowOK par rows) (rowSum rows) 65 99999999999999999999999999999999681586950154990772591318649332497752042353641881 221250277291275337881379326771662644668421588628 prefix65
    (checked_from_rows par rows 65 row65 row64 row63 get65 get64 get63 (directOK_of_stream par 65 row65 row64 row63 (by decide) rfl rfl rfl ((streamOK_kernel par 65 row65 row64 row63).trans localOK65)))
    (sum_from_row rows 65 row65 221250277291275337881379326771662644668421588628 get65 rfl localSum65)
theorem get66 : getRow rows 66 = row66 := getRow_of_fn rowAt 66 161 (by decide)
theorem prefix67 : CheckedPrefix (rowOK par rows) (rowSum rows) 67 99999999999999999999999999999999970304074624478169026412608689466410814620670422 :=
  prefix_succ (rowOK par rows) (rowSum rows) 66 99999999999999999999999999999999902837227446266110472697976104160396710775230509 67466847178212058553714632585306014103845439913 prefix66
    (checked_from_rows par rows 66 row66 row65 row64 get66 get65 get64 (directOK_of_stream par 66 row66 row65 row64 (by decide) rfl rfl rfl ((streamOK_kernel par 66 row66 row65 row64).trans localOK66)))
    (sum_from_row rows 66 row66 67466847178212058553714632585306014103845439913 get66 rfl localSum66)
theorem get67 : getRow rows 67 = row67 := getRow_of_fn rowAt 67 161 (by decide)
theorem prefix68 : CheckedPrefix (rowOK par rows) (rowSum rows) 68 99999999999999999999999999999999990925082070148064206552022619784447846520191144 :=
  prefix_succ (rowOK par rows) (rowSum rows) 67 99999999999999999999999999999999970304074624478169026412608689466410814620670422 20621007445669895180139413930318037031899520722 prefix67
    (checked_from_rows par rows 67 row67 row66 row65 get67 get66 get65 (directOK_of_stream par 67 row67 row66 row65 (by decide) rfl rfl rfl ((streamOK_kernel par 67 row67 row66 row65).trans localOK67)))
    (sum_from_row rows 67 row67 20621007445669895180139413930318037031899520722 get67 rfl localSum67)
theorem get68 : getRow rows 68 = row68 := getRow_of_fn rowAt 68 161 (by decide)
theorem prefix69 : CheckedPrefix (rowOK par rows) (rowSum rows) 69 99999999999999999999999999999999997230223248125795552628662951623661801566537219 :=
  prefix_succ (rowOK par rows) (rowSum rows) 68 99999999999999999999999999999999990925082070148064206552022619784447846520191144 6305141177977731346076640331839213955046346075 prefix68
    (checked_from_rows par rows 68 row68 row67 row66 get68 get67 get66 (directOK_of_stream par 68 row68 row67 row66 (by decide) rfl rfl rfl ((streamOK_kernel par 68 row68 row67 row66).trans localOK68)))
    (sum_from_row rows 68 row68 6305141177977731346076640331839213955046346075 get68 rfl localSum68)
theorem get69 : getRow rows 69 = row69 := getRow_of_fn rowAt 69 161 (by decide)
theorem prefix70 : CheckedPrefix (rowOK par rows) (rowSum rows) 70 99999999999999999999999999999999999155831898744513682189784053243458125922111453 :=
  prefix_succ (rowOK par rows) (rowSum rows) 69 99999999999999999999999999999999997230223248125795552628662951623661801566537219 1925608650618718129561121101619796324355574234 prefix69
    (checked_from_rows par rows 69 row69 row68 row67 get69 get68 get67 (directOK_of_stream par 69 row69 row68 row67 (by decide) rfl rfl rfl ((streamOK_kernel par 69 row69 row68 row67).trans localOK69)))
    (sum_from_row rows 69 row69 1925608650618718129561121101619796324355574234 get69 rfl localSum69)
theorem get70 : getRow rows 70 = row70 := getRow_of_fn rowAt 70 161 (by decide)
theorem prefix71 : CheckedPrefix (rowOK par rows) (rowSum rows) 71 99999999999999999999999999999999999743057447627395582861552465160302771150912271 :=
  prefix_succ (rowOK par rows) (rowSum rows) 70 99999999999999999999999999999999999155831898744513682189784053243458125922111453 587225548882881900671768411916844645228800818 prefix70
    (checked_from_rows par rows 70 row70 row69 row68 get70 get69 get68 (directOK_of_stream par 70 row70 row69 row68 (by decide) rfl rfl rfl ((streamOK_kernel par 70 row70 row69 row68).trans localOK70)))
    (sum_from_row rows 70 row70 587225548882881900671768411916844645228800818 get70 rfl localSum70)
theorem get71 : getRow rows 71 = row71 := getRow_of_fn rowAt 71 161 (by decide)
theorem prefix72 : CheckedPrefix (rowOK par rows) (rowSum rows) 72 99999999999999999999999999999999999921866151282348663444564842397173441626514787 :=
  prefix_succ (rowOK par rows) (rowSum rows) 71 99999999999999999999999999999999999743057447627395582861552465160302771150912271 178808703654953080583012377236870670475602516 prefix71
    (checked_from_rows par rows 71 row71 row70 row69 get71 get70 get69 (directOK_of_stream par 71 row71 row70 row69 (by decide) rfl rfl rfl ((streamOK_kernel par 71 row71 row70 row69).trans localOK71)))
    (sum_from_row rows 71 row71 178808703654953080583012377236870670475602516 get71 rfl localSum71)
end BidiscBohr.Anchor.Right
